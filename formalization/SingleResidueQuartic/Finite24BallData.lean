module

public import SingleResidueQuartic.Finite24Balls

/-!
# Finite rational readout data of §6

Untrusted center selection is followed by exact coefficient bounds on the
entire local root windows. Each primitive ball inequality is a separate
kernel-reduced rational comparison. The two endpoint balls retain enough
precision for the very small real parts of the residue; the seven middle
balls suffice for the differentiated quotient.
-/

@[expose] public section

namespace SingleResidueQuartic.Finite24

open Table
open scoped Table

def leftA : ComplexBall := ⟨⟨-669022355955918694036823489323496865792721563/2^170,
    39200528669292110990715121661478280414520453/2^170⟩, 1/2^120⟩
def leftBz : ComplexBall := ⟨⟨10276183387482911143550024852826562341458690479624/2^170,
    175380196479708350177887287417937873803456000079421/2^170⟩, 1/2^120⟩
def middleA : ComplexBall := ⟨⟨-553402322211286548480/2^90,
    32425917317067571199/2^90⟩, 1/2^40⟩
def middleBz : ComplexBall := ⟨⟨8500259669165361384652800/2^90,
    145071098353755500964741120/2^90⟩, 1/2^40⟩
def middleAu : ComplexBall := ⟨⟨8889024800518790184960/2^90,
    64851834634135142399/2^90⟩, 1/2^40⟩
def middleAz : ComplexBall := ⟨⟨2918332558536081408000/2^90,
    49806208999015789363200/2^90⟩, 1/2^40⟩
def middleBu : ComplexBall := ⟨⟨174689780934313915745042432/2^90,
    -1/2^90⟩, 1/2^40⟩
def middleBzu : ComplexBall := ⟨⟨17000519338330722769305600/2^90,
    -2330204517307197734246154240/2^90⟩, 1/2^40⟩
def middleBzz : ComplexBall := ⟨⟨3264099712959498771706675199/2^90,
    -191255842556220631154688000/2^90⟩, 1/2^40⟩
def rightA : ComplexBall := ⟨⟨-669022355955918694455319607035404824630461083/2^170,
    39200528669292110991246387890801115501061253/2^170⟩, 1/2^120⟩
def rightBz : ComplexBall := ⟨⟨10276183387482911143689293107246167622384841954824/2^170,
    175380196479708350190997072433970050914637725611581/2^170⟩, 1/2^120⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem leftA_bound : leftWindow.Bounds (Af) leftA := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem leftBz_bound : leftWindow.Bounds (dx Bf) leftBz := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem middleA_bound : middleWindow.Bounds (Af) middleA := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem middleBz_bound : middleWindow.Bounds (dx Bf) middleBz := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem middleAu_bound : middleWindow.Bounds (dy Af) middleAu := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem middleAz_bound : middleWindow.Bounds (dx Af) middleAz := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem middleBu_bound : middleWindow.Bounds (dy Bf) middleBu := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem middleBzu_bound : middleWindow.Bounds (dy (dx Bf)) middleBzu := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem middleBzz_bound : middleWindow.Bounds (dx (dx Bf)) middleBzz := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rightA_bound : rightWindow.Bounds (Af) rightA := by
  unfold Window.Bounds
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rightBz_bound : rightWindow.Bounds (dx Bf) rightBz := by
  unfold Window.Bounds
  decide +kernel


def leftResidueBall : ComplexBall := leftA.div leftBz
def rightResidueBall : ComplexBall := rightA.div rightBz
def middleResidueBall : ComplexBall := middleA.div middleBz
def middlePoleRateBall : ComplexBall := middleBu.neg.div middleBz
def middleNumeratorRateBall : ComplexBall :=
  middleAu.add (middleAz.mul middlePoleRateBall)
def middleDenominatorRateBall : ComplexBall :=
  middleBzu.add (middleBzz.mul middlePoleRateBall)
def middleResidueRateBall : ComplexBall :=
  (middleNumeratorRateBall.sub (middleResidueBall.mul middleDenominatorRateBall)).div middleBz

theorem leftBz_apart : leftBz.apart := by unfold ComplexBall.apart; decide +kernel
theorem rightBz_apart : rightBz.apart := by unfold ComplexBall.apart; decide +kernel
theorem middleBz_apart : middleBz.apart := by unfold ComplexBall.apart; decide +kernel
theorem middleA_apart : middleA.apart := by unfold ComplexBall.apart; decide +kernel

theorem leftResidueBall_positive : 1/2^86 < leftResidueBall.realLower := by decide +kernel
theorem rightResidueBall_negative : rightResidueBall.realUpper < -(1/2^86) := by decide +kernel

theorem middleResidueRateBall_lower : -1/40000 < middleResidueRateBall.realLower := by decide +kernel
theorem middleResidueRateBall_upper : middleResidueRateBall.realUpper < -1/100000 := by decide +kernel

end SingleResidueQuartic.Finite24
