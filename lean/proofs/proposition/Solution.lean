-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.ArithUnits.SmallFieldTriangularReversibility

private theorem nhanForgetPeriod (F : Type) [Field F]
    (h : SmallFieldTriangularReversibility.SixPeriodicReversal F) :
    nhanTriangularReversibility F := by
  unfold SmallFieldTriangularReversibility.SixPeriodicReversal at h
  rcases h with ⟨A, P, htri, hdiag, _, hreverse, htwo⟩
  unfold nhanTriangularReversibility
  refine ⟨A, P, ?_, hdiag, ?_, hreverse, ?_⟩
  · intro i j hij
    exact (htri i j hij).1
  · intro i j hij
    exact (htri i j hij).2
  · rintro ⟨S, T, hS, hT, hA⟩
    exact htwo S T hS hT hA.symm

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨h₂, h₃⟩ := SmallFieldTriangularReversibility.result
  exact ⟨nhanForgetPeriod (ZMod 2) h₂, nhanForgetPeriod (ZMod 3) h₃⟩
