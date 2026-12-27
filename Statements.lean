import SuperabundantBounds
open SuperabundantBounds Filter Real
open scoped Topology
#print AEexponents
#print WindowInput
#print PairInput
#print ppTop
#print scaleSA
#print logMaxSA
#print factorMaximum
#check windows_verified
#check pairs_verified
#check tail_upper_verified
#check large_upper_verified
#check theorem51_verified
#check max_limit_verified
#check logarithms_verified
#check corollary52_verified
#check units_verified
#check aeExponents_verified
#check original_transfer_verified
example : AEexponents := aeExponents_verified
example : Tendsto (fun x : PPInput => log (SuperabundantBounds.M x.val) / scaleSA x) ppTop (𝓝 1) := max_limit_verified
example : Tendsto (fun d : ℕ => log (SuperabundantBounds.M d) / factorMaximum scaleSA d) atTop (𝓝 1) :=
  corollary52_verified
