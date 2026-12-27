import Tilt
namespace Tile
open Finset
def balance (s : Finset Point) : ℤ := ∑ x ∈ s, color x

theorem signs {n : ℕ} {u : Finset (Finset Point)} (h : ferudunTiling n u)
    {s : Finset Point} (hs : s ∈ u) :
    (balance s).natAbs = ferudunImbalance s ∧
    (balance s).natAbs % 2 = n % 2 := by
  let a := (s.filter (fun x => x 0 % 3 = 1)).card
  let b := (s.filter (fun x => x 0 % 3 = 2)).card
  have val (x : Point) (hx : x ∈ s) : x 0 % 3 = 1 ∨ x 0 % 3 = 2 := by
    obtain ⟨_,r,e,t⟩ := (h.2.2.2.1 x).mpr ⟨s,hs,hx⟩
    rw [(t 0).2]
    exact e
  have add : a + b = n := by
    have z : s.filter (fun x => x 0 % 3 = 2) =
        s.filter (fun x => ¬ x 0 % 3 = 1) := by
      ext x
      simp only [mem_filter]
      exact and_congr_right fun hx => by have := val x hx;omega
    unfold a b
    rw [z,card_filter_add_card_filter_not,(h.2.1 s hs).1]
  have eq : balance s = (a : ℤ)-b := by
    calc
      _ = ∑ x ∈ s, ((if x 0 % 3 = 1 then (1:ℤ) else 0) -
          (if x 0 % 3 = 2 then (1:ℤ) else 0)) := by
        apply sum_congr rfl
        intro x hx
        have := val x hx
        unfold color
        split_ifs <;> omega
      _ = _ := by
        rw [sum_sub_distrib,← sum_filter,← sum_filter]
        simp [a,b]
  rw [eq]
  exact ⟨rfl,by omega⟩

theorem same {n : ℕ} {u : Finset (Finset Point)} (h : ferudunTiling n u)
    {s t : Finset Point} (hs : s ∈ u) (ht : t ∈ u) :
    (balance s).natAbs = (balance t).natAbs := by
  obtain ⟨σ,e,b,he,f⟩ := h.2.2.1 s hs t ht
  let g := fun x : Point => fun i => e*x (σ i)+3*b i
  have inj : Function.Injective g := by
    intro x y eq
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    have v := congrFun eq i
    rcases he with rfl|rfl <;> simpa [g] using v
  have z : balance t = e * balance s := by
    change s.image g = t at f
    rw [← f,balance,balance,sum_image inj.injOn,mul_sum]
    apply sum_congr rfl
    intro x hx
    obtain ⟨_,r,a,d⟩ := (h.2.2.2.1 x).mpr ⟨s,hs,hx⟩
    have p := d 0
    have q := d (σ 0)
    unfold color g
    rcases he with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> split_ifs <;> omega
  rw [z,Int.natAbs_mul]
  rcases he with rfl|rfl <;> simp
end Tile
