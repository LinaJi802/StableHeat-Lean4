import StableHeat.Cert.Trace.R440
import StableHeat.Cert.Trace.R460
import StableHeat.Cert.Trace.R480

/-!
The result of the two 500-step kernel calculations. No native evaluation
is used to establish the two Boolean equalities.
-/
namespace StableHeat.Cert
set_option maxRecDepth 25000

theorem certifiedLower : verifyLower = true := by
  have h0 : run aMinus true wMinus 0 = some L.B0.e0 := by decide +kernel
  have h20 := L.B0.block0 h0
  have h40 := L.B20.block20 h20
  have h60 := L.B40.block40 h40
  have h80 := L.B60.block60 h60
  have h100 := L.B80.block80 h80
  have h120 := L.B100.block100 h100
  have h140 := L.B120.block120 h120
  have h160 := L.B140.block140 h140
  have h180 := L.B160.block160 h160
  have h200 := L.B180.block180 h180
  have h220 := L.B200.block200 h200
  have h240 := L.B220.block220 h220
  have h260 := L.B240.block240 h240
  have h280 := L.B260.block260 h260
  have h300 := L.B280.block280 h280
  have h320 := L.B300.block300 h300
  have h340 := L.B320.block320 h320
  have h360 := L.B340.block340 h340
  have h380 := L.B360.block360 h360
  have h400 := L.B380.block380 h380
  have h420 := L.B400.block400 h400
  have h440 := L.B420.block420 h420
  have h460 := L.B440.block440 h440
  have h480 := L.B460.block460 h460
  have h500 := L.B480.block480 h480
  rw [verifyLower, h500]
  decide +kernel

theorem certifiedUpper : verifyUpper = true := by
  have h0 : run aPlus false wPlus 0 = some R.B0.e0 := by decide +kernel
  have h20 := R.B0.block0 h0
  have h40 := R.B20.block20 h20
  have h60 := R.B40.block40 h40
  have h80 := R.B60.block60 h60
  have h100 := R.B80.block80 h80
  have h120 := R.B100.block100 h100
  have h140 := R.B120.block120 h120
  have h160 := R.B140.block140 h140
  have h180 := R.B160.block160 h160
  have h200 := R.B180.block180 h180
  have h220 := R.B200.block200 h200
  have h240 := R.B220.block220 h220
  have h260 := R.B240.block240 h240
  have h280 := R.B260.block260 h260
  have h300 := R.B280.block280 h280
  have h320 := R.B300.block300 h300
  have h340 := R.B320.block320 h320
  have h360 := R.B340.block340 h340
  have h380 := R.B360.block360 h360
  have h400 := R.B380.block380 h380
  have h420 := R.B400.block400 h400
  have h440 := R.B420.block420 h420
  have h460 := R.B440.block440 h440
  have h480 := R.B460.block460 h460
  have h500 := R.B480.block480 h480
  rw [verifyUpper, h500]
  decide +kernel

end StableHeat.Cert
