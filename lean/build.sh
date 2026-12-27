#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
modules=(Statement Cells Boundary Slots Ends Charge Credit Product Window Spread
         Bounds Average Tag Jumps Martingale Maximum Idle Trace Sandwich Blocks Sums Reduction Early Drift Linear
         Cesaro Rates Obstacles Stopping Survival Midpoint Misses Runs Waiting Oriented
         Overshoot Holds Center Motion Prediction SlowVariance
         Evolve Split Covariance Mirror Rise Compare SumTails TailStep TailScale Close
         Ranks Exchange PairKernel Crossing Persistent Radius RadialMean Downhill SmallDepth
         RadialFall InversePower Bonus Potential Cutoff Forget Polynomial Theorem
         StatementA Weights Poisson Clock Reach Harmonic Empirical Envelope Stationary Main
         Smooth PowerNorm SmoothStep SmoothGap Energy Cubic PairFourth SquareMemory SquareSandwich
         Second Boxes Cluster Equilibrium Target RootTransfer SlopeTarget Fitted FitEnergy FitDrift
         Amplify LocalCharge LocalProduct LiftContrast SlopeTest SmallDrift SmallStationary
         EmpiricalBound ArcDrift EdgeTail ValleyTest ValleyDrift AreaTail Opposition Coherence
         FitRadius FitCut FitInner CutPersistence Segment SegmentMass ResidualDrop ActiveCuts
         TwoFits FitSupport FitDeficits FitProbe LowBlock BlockSymmetry Spreading Neighbor
         ChargeRotation SensorPair BlockCharge VarianceScale BlockWeak WeakStationary Scales
         WeakStep BlockBound Capped DyadCover CapBudget CapContract CapLimit CapIteration
         EdgeScales EdgeDecay SeriesCover SlopeMoment UsableSlope DyadicWait LongRuns ExcessWait
         WaitSeries WaitControl LocalToll ColumnsLocal WindowFuel LatePeak EarlyPeak ScanWindow
         WindowMean PeakWindow PeakTail SpatialWindow ScaleDistance JointDecay DistanceSum
         ListWindows ColumnBudget ContrastStep ContrastMax SiblingWeight SiblingArc SiblingCost
         DyadicTree SlopeMaximum FineLevels LevelEstimate ChainGap SharpStationary Exact)
diff -u <(printf '%s.lean\n' "${modules[@]}" | sort) <(printf '%s\n' *.lean | sort)
if grep -nwE 'sorry|admit|axiom|sorryAx|native_decide|unsafe' "${modules[@]/%/.lean}"; then
    exit 1
fi
for name in "${modules[@]}"; do
    printf 'Compiling %s\n' "$name"
    nice -n 15 lean -j1 -s16384 -M6000 -DElab.async=false -DwarningAsError=true \
        -o ".build/$name.olean" "$name.lean"
    nice -n 15 leanchecker -v "$name" 2>&1 | tee .build/replay.log
    grep -Fxq "replaying $name" .build/replay.log
    if grep -iE 'warning|error' .build/replay.log; then exit 1; fi
done
{
    printf 'import %s\n' "${modules[@]}"
    printf 'open Lean in\nrun_cmd do\n  let env ← getEnv\n  let mut count := 0\n  for name in ['
    printf '\x60%s, ' "${modules[@]}"
    cat <<'LEAN'
  ] do
    let some idx := env.getModuleIdx? name | throwError "missing {name}"
    let cs := env.header.moduleData[idx.toNat]!.constNames
    count := count + cs.size
    for c in cs do
      for ax in ← collectAxioms c do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{c} depends on {ax}"
    logInfo m!"{name} checked {cs.size} constants"
  logInfo m!"Total local declarations {count}"
#print axioms RingGap.nearRoot
#print axioms RingGap.main
#print axioms RingGap.secondMoment
#print axioms RingGap.equilibrium
#print axioms RingGap.Fit.exists_certificate
#print axioms RingGap.Fit.generator
#print axioms RingGap.Small.stationary
#print axioms RingGap.Block.contract
#print axioms RingGap.Arc.product
#print axioms RingGap.Lift.jump_bound
#print axioms RingGap.rootSquare_of_stationary
#print axioms RingGap.root_of_square
#print axioms RingGap.exact_iff_stationary
#print axioms RingGap.invariant_fourth
#print axioms RingGap.invariant_tail
#print axioms RingGap.Valley.coherence
#print axioms RingGap.Fit.raw_drift
#print axioms RingGap.Fit.cut_drift
#print axioms RingGap.retain
#print axioms RingGap.Fit.all_active
#print axioms RingGap.Fit.detect
#print axioms RingGap.Fit.activation
#print axioms RingGap.Fit.low_block
#print axioms RingGap.Fit.neighbor
#print axioms RingGap.Fit.weak
#print axioms RingGap.Fit.block_bound
#print axioms RingGap.Fit.iterate
#print axioms RingGap.Fit.edge_decay
#print axioms RingGap.Fit.slopeGain
#print axioms RingGap.Sharp.control
#print axioms RingGap.Sharp.budget
#print axioms RingGap.Sharp.chain_gap
#print axioms RingGap.sharpStationary
#print axioms RingGap.ringExact
#print axioms RingGap.exactSecondMoment
#print axioms RingGap.problem9_1
LEAN
} > .build/Audit.lean
nice -n 15 lean -j1 -s16384 -M6000 -DElab.async=false -DwarningAsError=true .build/Audit.lean
