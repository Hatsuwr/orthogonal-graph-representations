module

public import P11.Complete
public import P11.Gram

@[expose] public section

/-! Exterior binary measurements on normalized alternating coordinates. -/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11
namespace Wedge

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def anti (C I : Type) [Fintype C] [DecidableEq C] [DecidableEq I] :
    Matrix (C → I) (C → I) ℂ := compound C (1 : Matrix I I ℂ)

def lift (C : Type) [Fintype C] [DecidableEq C] (A : Matrix I I ℂ) :
    Matrix (C → I) (C → I) ℂ :=
  1 - anti C I + compound C A

def reflect (x : Matrix I Unit ℂ) : Matrix I I ℂ := 1 - x * xᴴ - x * xᴴ

def yes (C : Type) [Fintype C] [DecidableEq C] (x : Matrix I Unit ℂ) :
    Matrix (C → I) (C → I) ℂ :=
  (2:ℂ)⁻¹ • (1 - lift C (reflect x))

def gate (C : Type) [Fintype C] [DecidableEq C] (x : Matrix I Unit ℂ) (b : Bool) :
    Matrix (C → I) (C → I) ℂ :=
  if b then yes C x else 1 - yes C x

def state (P : Matrix I C ℂ) : (C → I) → ℂ :=
  (↑(Real.sqrt (mult C)):ℂ)⁻¹ • amplitude P

end Wedge
end P11