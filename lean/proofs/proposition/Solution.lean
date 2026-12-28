import Target
import Balance

open Tile Finset

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn u h
  have all : u.biUnion id = cells n := by
    ext x
    rw [mem_biUnion,Tile.mem,h.2.2.2.1]
    rfl
  have tot : (∑ t ∈ u, balance t) = (n : ℤ) := by
    rw [← Tile.total,← all,sum_biUnion]
    · rfl
    intro s hs t ht e
    exact disjoint_left.mpr (fun {x} a b => e (h.2.2.2.2 s hs t ht x a b))
  have claim (s : Finset Point) (hs : s ∈ u) :
      ferudunImbalance s ∣ n ∧ ferudunImbalance s % 2 = n % 2 ∧
      n / ferudunImbalance s % 2 = n % 2 := by
    let e := ferudunImbalance s
    let a := (u.filter (fun t => balance t ≥ 0)).card
    let b := (u.filter (fun t => ¬ balance t ≥ 0)).card
    have eq : a+b = n := by
      unfold a b
      rw [card_filter_add_card_filter_not,h.1]
    have factor : (n : ℤ) = (a-b:ℤ)*e := by
      rw [← tot]
      calc
        _ = ∑ t ∈ u, ((if balance t ≥ 0 then (e:ℤ) else 0) -
             (if ¬ balance t ≥ 0 then (e:ℤ) else 0)) := by
          apply sum_congr rfl
          intro t ht
          have q : (balance t).natAbs = e := (Tile.same h ht hs).trans (signs h hs).1
          split_ifs <;> omega
        _ = _ := by
          rw [sum_sub_distrib,← sum_filter,← sum_filter]
          simp [a,b,sub_mul]
    have pos : 0 < (a:ℤ)-b := by
      by_contra! z
      have f := mul_nonpos_of_nonpos_of_nonneg z (Int.natCast_nonneg e)
      omega
    have ab : b ≤ a := by omega
    have p : n = (a-b)*e := by
      exact_mod_cast (show (n:ℤ) = (↑(a-b:ℕ):ℤ)*e by rw [Nat.cast_sub ab];exact factor)
    have pe : 0 < e := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at p;omega)
    have d : n/e = a-b := by rw [p,Nat.mul_div_cancel _ pe]
    have par := (signs h hs).2
    rw [(signs h hs).1] at par
    exact ⟨⟨a-b,by rw [mul_comm];exact p⟩,par,by change n / e % 2 = _;omega⟩
  refine ⟨claim,?_⟩
  obtain ⟨s,hs⟩ := card_pos.mp (h.1.symm ▸ hn : 0 < u.card)
  obtain ⟨d,p,q⟩ := claim s hs
  intro e
  obtain ⟨a,ha⟩ := (show 2 ∣ ferudunImbalance s by omega)
  obtain ⟨b,hb⟩ := (show 2 ∣ n / ferudunImbalance s by omega)
  have z : 4 ∣ n := by
    refine ⟨a*b,?_⟩
    calc
      n = ferudunImbalance s * (n / ferudunImbalance s) := (Nat.mul_div_cancel' d).symm
      _ = _ := by rw [hb,ha];ring
  omega
