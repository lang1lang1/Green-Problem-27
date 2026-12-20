import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Green27.Clique

def alpha (b : ℕ) : ℝ := if b = 2 then 1 else 3
def quad (b : ℕ) (x : ℝ) : ℝ := x * (x + alpha b) / 2
def inv (b L : ℕ) : ℝ := Real.sqrt ((alpha b / 2)^2 + 2 * (L:ℝ)) - alpha b / 2
def bound (b L : ℕ) : ℝ := (b:ℝ) ^ inv b L
def threshold (b : ℕ) : ℕ := if b = 2 then 3 else 2

end Green27.Clique
