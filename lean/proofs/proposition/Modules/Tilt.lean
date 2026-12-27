import Cells
namespace Tile
open Finset

def color (x : Point) : ℤ := if x 0 % 3 = 1 then 1 else -1

theorem total (n : ℕ) : (∑ x ∈ cells n, color x) = n := by
  have inj : Set.InjOn (fun p => encode p n) (↑((range n) ×ˢ (range n)) : Set (ℕ × ℕ)) := by
    apply card_image_iff.mp
    rw [card_product,card_range,← pow_two]
    exact size n
  unfold cells
  rw [sum_image inj,sum_product]
  have row (i : ℕ) (hi : i < n) :
      (∑ j ∈ range n, color (encode (i,j) n)) = 2*((n : ℤ)-i)-n := by
    have f (j : ℕ) : color (encode (i,j) n) = (if j < n-i then (2:ℤ) else 0) - 1 := by
      unfold color encode
      split_ifs <;> simp_all <;> omega
    simp only [f,sum_sub_distrib,← sum_filter]
    have e : (range n).filter (fun j => j < n-i) = range (n-i) := by
      ext j
      simp
      omega
    rw [e,sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_sub hi.le]
    ring
  rw [sum_congr rfl (fun i hi => row i (mem_range.mp hi))]
  have eq : (∑ i ∈ range n, (i : ℤ)) * 2 = (n : ℤ)*(n-1) := by
    clear inj row
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      linarith
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  linarith
end Tile
