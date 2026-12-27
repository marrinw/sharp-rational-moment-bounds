module
public import Moments.Omitted
@[expose] public section

/-! A prime gap cutoff obtained by counting allowed blocks of binary digits. -/
open Finset Filter Topology
namespace Moments.Cycles
noncomputable section
open scoped Classical

/-- Nonzero residues whose entire forward doubling orbit stays in [1,m]. -/
def trapped (m p : ℕ) : Finset ℕ :=
  (Icc 1 m).filter fun i => ∀ j : ℕ, 2^j*i % p ∈ Icc 1 m

lemma closed {i m p : ℕ} (hi : i ∈ trapped m p) (b : ℕ) : 2^b*i % p ∈ trapped m p := by
  have hh := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨hh b,fun k => ?_⟩
  rw [Nat.mul_mod_mod,← mul_assoc,← pow_add]
  exact hh _

def blockIndex (B p k i : ℕ) := B^k*i/p

lemma blockIndex_bound {m p b B : ℕ} (hp : m < p) (hb : B = 2^b)
    (hB : B*m < (B-1)*p) (k : ℕ) :
    ((trapped m p).image (blockIndex B p k)).card ≤ (B-1)^k := by
  have hp0 : 0 < p := by omega
  induction k with
  | zero =>
    rw [pow_zero]
    apply le_trans _ (card_singleton (0:ℕ)).le
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h := (mem_Icc.mp (mem_filter.mp hi).1).2
    simp [blockIndex,Nat.div_eq_of_lt (h.trans_lt hp)]
  | succ k ih =>
    let A := (trapped m p).image (blockIndex B p k)
    let S := (range (B-1)) ×ˢ A
    let g := fun z : ℕ × ℕ => z.2 + B^k*z.1
    have hs : (trapped m p).image (blockIndex B p (k+1)) ⊆ S.image g := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have h := (mem_Icc.mp (mem_filter.mp hi).1).2
      refine mem_image.mpr ⟨(B*i/p,blockIndex B p k (B*i%p)),mem_product.mpr ⟨?_,?_⟩,?_⟩
      · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp0).mpr
          ((Nat.mul_le_mul_left B h).trans_lt hB))
      · exact mem_image_of_mem _ (hb.symm ▸ closed hi b)
      · change (B^k*(B*i%p))/p + B^k*(B*i/p) = B^(k+1)*i/p
        rw [← Nat.add_mul_div_left _ _ hp0]
        congr 1
        rw [pow_succ,mul_assoc (B^k) B i]
        conv_rhs => rw [← Nat.mod_add_div (B*i) p]
        ring
    apply (card_le_card hs).trans
    apply card_image_le.trans
    unfold S
    rw [card_product,card_range,pow_succ']
    exact Nat.mul_le_mul_left _ ih

lemma trapped_bound {m p b B : ℕ} (hp : m < p) (hb : B = 2^b)
    (hB : B*m < (B-1)*p) (k : ℕ) :
    (trapped m p).card ≤ (B-1)^k * (p/B^k+1) := by
  have h0 : 0 < B^k := by rw [hb];positivity
  have hp0 : 0 < p := by omega
  let g := fun i => (blockIndex B p k i, (B^k*i%p)/B^k)
  let S := (trapped m p).image (blockIndex B p k) ×ˢ range (p/B^k+1)
  have hg : (trapped m p).card ≤ S.card := by
    apply card_le_card_of_injOn g
    · intro i hi
      exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt _ hp0).le))⟩
    · intro i _ j _ he
      have h1 : B^k*i/p = B^k*j/p := congrArg Prod.fst he
      have h2 : (B^k*i%p)/B^k = (B^k*j%p)/B^k := congrArg Prod.snd he
      have h3 := Nat.div_add_mod (B^k*i) p
      rw [h1] at h3
      have h4 := Nat.div_add_mod (B^k*j) p
      have h5 := Nat.div_add_mod (B^k*i%p) (B^k)
      rw [h2] at h5
      have h6 := Nat.div_add_mod (B^k*j%p) (B^k)
      have h7 := Nat.mod_lt (B^k*i%p) h0
      have h8 := Nat.mod_lt (B^k*j%p) h0
      rcases lt_trichotomy i j with h|h|h
      · have := Nat.mul_le_mul_left (B^k) (show i+1 ≤ j by omega)
        rw [Nat.mul_add,mul_one] at this
        linarith only [h3,h4,h5,h6,h7,h8,this,Nat.zero_le (B^k*i%p%B^k),Nat.zero_le (B^k*j%p%B^k)]
      · exact h
      · have := Nat.mul_le_mul_left (B^k) (show j+1 ≤ i by omega)
        rw [Nat.mul_add,mul_one] at this
        linarith only [h3,h4,h5,h6,h7,h8,this,Nat.zero_le (B^k*i%p%B^k),Nat.zero_le (B^k*j%p%B^k)]
  unfold S at hg
  rw [card_product,card_range] at hg
  exact hg.trans (Nat.mul_le_mul_right _ (blockIndex_bound hp hb hB k))

def Room (m p : ℕ) : Prop := 3*(3*(trapped m p).card+1) < p-m

lemma sparsity (c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → 6*n < p → p ≤ 32*n/3 → n ≤ c*(p-6*n) → Room (6*n) p := by
  let b := 6*c+2
  let B := 2^b
  have hb : 6*c+2 < B := Nat.lt_two_pow_self
  have hB0 : 0 < B := by omega
  have hB' : (↑(B-1:ℕ):ℝ)/B < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < B)]
    exact_mod_cast (show B-1 < B by omega)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1 / ↑(396*c:ℕ) by positivity) hB'
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hk
  have hk' : (B-1)^k*(396*c) < B^k := by exact_mod_cast hk
  refine ⟨B^k+6*c,fun n p hn hp hpu hgap => ?_⟩
  have hB : B*(6*n) < (B-1)*p := by
    have h4 : 6*n < (B-1)*(p-6*n) := by
      have he := Nat.mul_le_mul_right (p-6*n) (show 6*c+1 ≤ B-1 by omega)
      rw [add_mul,mul_assoc,one_mul] at he
      omega
    have he : (B-1)*p = (B-1)*(p-6*n)+(B-1)*(6*n) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel hp.le]
    rw [he]
    calc
      _ = 6*n+(B-1)*(6*n) := by
        rw [add_comm,← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hB0]
      _ < _ := Nat.add_lt_add_right h4 _
  have ht := trapped_bound hp (show B=2^b from rfl) hB k
  have h5 : (p/B^k+1)*B^k ≤ 22*n := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self p (B^k)
    omega
  have hs : (trapped (6*n) p).card*(18*c) < n := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (B^k))
    calc
      _ ≤ (B-1)^k*(p/B^k+1)*(18*c)*B^k := by gcongr
      _ = (B-1)^k*(18*c)*((p/B^k+1)*B^k) := by ring
      _ ≤ (B-1)^k*(18*c)*(22*n) := Nat.mul_le_mul_left _ h5
      _ = n*((B-1)^k*(396*c)) := by ring
      _ < n*B^k := Nat.mul_lt_mul_of_pos_left hk' (by omega)
  unfold Room
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le c)
  rw [show c*(3*(3*(trapped (6*n) p).card+1)) = 9*(c*(trapped (6*n) p).card)+3*c by ring]
  rw [show (trapped (6*n) p).card*(18*c) = 18*(c*(trapped (6*n) p).card) by ring] at hs
  omega


def bad (n : ℕ) := (Icc (6*n+1) (32*n/3)).filter fun p => ¬Room (6*n) p
def cutoff (n : ℕ) := max (Nat.sqrt (32*n)) ((bad n).sup fun p => p-6*n)

theorem cutoff_room {n p : ℕ} (h : 6*n+cutoff n < p) (hu : p ≤ 32*n/3) :
    Room (6*n) p := by
  by_contra hbad
  have e : p ∈ bad n := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hbad⟩
  have : p-6*n ≤ cutoff n :=
    le_trans (Finset.le_sup (f:=fun t => t-6*n) e) (le_max_right _ _)
  omega

theorem cutoff_top : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*b)] with n hn
  have h : b ≤ (32*n).sqrt := by
    by_contra! e
    have := Nat.sqrt_lt.mp e
    omega
  exact h.trans (le_max_left _ _)

lemma cutoff_small {c : ℕ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, c*cutoff n < n := by
  obtain ⟨N,hN⟩ := sparsity c hc
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (c*c*32)] with n hn hbig
  have h1 : c*(32*n).sqrt < n := by
    by_contra! he
    have hh : n*n ≤ c*c*(32*n) := by
      calc
        _ ≤ (c*(32*n).sqrt)*(c*(32*n).sqrt) := Nat.mul_le_mul he he
        _ = c*c*((32*n).sqrt*(32*n).sqrt) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
    rw [← mul_assoc] at hh
    exact (Nat.mul_lt_mul_of_pos_right hbig (by omega : 0 < n)).not_ge hh
  have h2 : c*((bad n).sup fun p => p-6*n) < n := by
    by_cases e : (bad n).Nonempty
    · obtain ⟨p,hp,he⟩ := (bad n).exists_mem_eq_sup e (fun p => p-6*n)
      rw [he]
      obtain ⟨hp,hbad⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Icc.mp hp
      exact lt_of_not_ge fun h => hbad (hN n p hn hl hu h)
    rw [not_nonempty_iff_eq_empty.mp e]
    simpa using (show 0 < n by omega)
  unfold cutoff
  rcases le_total (32*n).sqrt ((bad n).sup fun p => p-6*n) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem cutoff_limit : Tendsto (fun n => (cutoff n:ℝ)/n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c,hc⟩ := exists_nat_gt (1/ε)
  have hc0 : (0:ℝ) < c := lt_trans (by positivity) hc
  filter_upwards [cutoff_small (by exact_mod_cast hc0 : 0 < c),eventually_gt_atTop 0] with n h hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_trans _ ((one_div_lt hc0 hε).mpr hc)
  rw [div_lt_div_iff₀ hn0 hc0,one_mul,mul_comm]
  exact_mod_cast h


end
end Moments.Cycles
