import Challenge
import BlockTensor
import OfficialGroundFibers
import EnergySpacing
import DefectTransfer
import Mathlib.Tactic

/-! PC-3072, §5. Draft against the registered Config/Operator/embedBlock
interface visible in BlockTensor.lean. All amplitudes below are explicit
functions on official configurations. No row-ratio premise is used.
The restricted Challenge and newest collaborator bridge were unavailable;
this module was initially uncompiled; see the recorded third build. -/
namespace PC3072OfficialExtra
open PC003072 PC3072BlockTensor PC3072Energy
open PC3072WordReduction (Letter)
open PC3072WordReduction.Letter
open PC3072IntegerMPS (wordProduct)
open scoped BigOperators
noncomputable section

-- p,z are the official +1 and 0 spin constructors, respectively. Keeping
-- them explicit avoids guessing their constructor names in the restricted file.
def lab (p z x : Spin) : Letter := if x=p then plus else if x=z then zero else minus
def d (p z x : Spin) : ℕ := if x=p then 0 else if x=z then 1 else 2

def grade {n : ℕ} (p z : Spin) (s : Config n) : ℕ := ∑ i, d p z (s i)
def pos {n : ℕ} (i : Fin n) : ℕ := i.val+1

def cfg {n : ℕ} (p z : Spin) (S : Finset (Fin n)) : Config n :=
  fun i => if i∈S then z else p

def allPlus {n : ℕ} (p : Spin) : Config n := fun _ => p

theorem grade_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n)) :
    grade p z (cfg p z S)=S.card := by
  classical
  have h (i : Fin n) : d p z (cfg p z S i)=if i∈S then 1 else 0 := by
    by_cases hi : i∈S <;> simp [cfg,d,hi,hpz,Ne.symm hpz]
  simp [grade,h,Finset.sum_ite]

theorem grade_zero {n : ℕ} (p z : Spin) (a : Config n) (h : grade p z a=0) :
    a=allPlus p := by
  funext i
  have hi : d p z (a i) ≤ grade p z a := by
    exact Finset.single_le_sum (f := fun j : Fin n => d p z (a j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change a i=p
  by_contra hn
  by_cases hz : a i=z <;> simp [d,hn,hz,h] at hi <;> simp_all

theorem grade_one {n : ℕ} (p z : Spin) (hpz : p≠z) (a : Config n)
    (h : grade p z a=1) : ∃ k : Fin n, a=cfg p z {k} := by
  classical
  have hex : ∃ k : Fin n, a k≠p := by
    by_contra hh
    push_neg at hh
    simp [grade,d,hh] at h
  obtain ⟨k,hk⟩ := hex
  have hkle : d p z (a k) ≤ grade p z a := by
    exact Finset.single_le_sum (f := fun j : Fin n => d p z (a j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hkz : a k=z := by
    by_contra hz
    simp [d,hk,hz,h] at hkle
  have hdk : d p z (a k)=1 := by simp [d,hk,hkz,Ne.symm hpz]
  refine ⟨k,?_⟩
  funext i
  by_cases hi : i=k
  · subst i; simp [cfg,hkz]
  · have hsub : ({i,k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (j : Fin n) _ _ => Nat.zero_le (d p z (a j)))
    change (∑ j ∈ ({i,k} : Finset (Fin n)),d p z (a j)) ≤ grade p z a at hle
    rw [Finset.sum_insert (by simpa using hi),Finset.sum_singleton,hdk,h] at hle
    have hip : a i=p := by
      by_contra hn
      by_cases hz : a i=z <;> simp [d,hn,hz,Ne.symm hpz] at hle <;> omega
    simp [cfg,hi,hip]

-- A recursive finite slice, so all ordering facts are proved by induction,
-- without assuming a sorted defect-list correspondence.
def slice {α : Type*} (f : ℕ→α) (a : ℕ) : ℕ→List α
  | 0 => []
  | m+1 => f a :: slice f (a+1) m

theorem slice_length {α : Type*} (f : ℕ→α) (a m : ℕ) : (slice f a m).length=m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp [slice,ih]

theorem slice_append {α : Type*} (f : ℕ→α) (a m k : ℕ) :
    slice f a (m+k)=slice f a m++slice f (a+m) k := by
  induction m generalizing a with
  | zero => simp [slice]
  | succ m ih =>
    rw [show m+1+k=(m+k)+1 by omega,slice,slice,ih]
    simp [show a+1+m=a+(m+1) by omega]

theorem slice_congr {α : Type*} (f g : ℕ→α) (a m : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+m → f i=g i) : slice f a m=slice g a m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [slice,List.cons.injEq]
    exact ⟨h a (by omega) (by omega),ih (a+1) (fun i hi hj => h i (by omega) (by omega))⟩

def scan (f : ℕ→Bool) (a m : ℕ) : List ℕ :=
  PC3072Transfer.positions a (slice f a m)

theorem positions_append (u v : List Bool) (a : ℕ) :
    PC3072Transfer.positions a (u++v)=
      PC3072Transfer.positions a u++PC3072Transfer.positions (a+u.length) v := by
  induction u generalizing a with
  | nil => simp [PC3072Transfer.positions]
  | cons b u ih =>
    cases b <;> simp [PC3072Transfer.positions,ih,show a+1+u.length=a+(u.length+1) by omega]

theorem scan_append (f : ℕ→Bool) (a m k : ℕ) :
    scan f a (m+k)=scan f a m++scan f (a+m) k := by
  simp [scan,slice_append,positions_append,slice_length]

theorem scan_none (f : ℕ→Bool) (a m : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+m → f i=false) : scan f a m=[] := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have ha := h a (by omega) (by omega)
    have ht := ih (a+1) (fun i hi hj => h i (by omega) (by omega))
    simpa [scan,slice,PC3072Transfer.positions,ha] using ht

theorem scan_one (f : ℕ→Bool) (a m j : ℕ) (hj : a<j ∧ j≤a+m)
    (hf : ∀ i : ℕ, a ≤ i → i < a+m → (f i=true ↔ i+1=j)) : scan f a m=[j] := by
  let l := j-1-a
  have hl : a+l=j-1 := by dsimp [l]; omega
  have hlen : m=l+1+(a+m-j) := by dsimp [l]; omega
  have hpre : scan f a l=[] := scan_none f a l (fun i hi hlt => by
    have hh := hf i hi (by omega)
    cases hb : f i
    · rfl
    · have he := hh.mp hb; omega)
  have hmid : f (a+l)=true := (hf _ (by omega) (by omega)).2 (by omega)
  have hsuf : scan f j (a+m-j)=[] := scan_none f j _ (fun i hi hlt => by
    have hh := hf i (by omega) (by omega)
    cases hb : f i
    · rfl
    · have he := hh.mp hb; omega)
  have hm : scan f (a+l) 1=[j] := by
    simp [scan,slice,PC3072Transfer.positions,hmid,show a+l+1=j by omega]
  rw [hlen,scan_append,scan_append,hpre,hm,show a+(l+1)=j by omega,hsuf] <;> rfl

theorem scan_exact (f : ℕ→Bool) (a m : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (· < ·)) (hb : ∀ j∈xs,a<j ∧ j≤a+m)
    (hf : ∀ i : ℕ, a ≤ i → i < a+m → (f i=true ↔ i+1∈xs)) : scan f a m=xs := by
  induction xs generalizing a m with
  | nil =>
    apply scan_none
    intro i hi hj
    have hh := hf i hi hj
    cases h : f i <;> simp_all
  | cons j xs ih =>
    have hj := hb j (by simp)
    have hp := (List.pairwise_cons.mp hs).1
    have ht := (List.pairwise_cons.mp hs).2
    have hlen : m=(j-a)+(a+m-j) := by omega
    have hfirst : scan f a (j-a)=[j] := by
      apply scan_one f a _ j (by omega)
      intro i hi hi'
      rw [hf i hi (by omega),List.mem_cons]
      constructor
      · rintro (he|hm)
        · exact he
        · have := hp _ hm; omega
      · exact Or.inl
    have hrest : scan f j (a+m-j)=xs := by
      apply ih j _ ht
      · intro x hx; have := hp x hx; have := hb x (by simp [hx]); omega
      · intro i hi hi'
        rw [hf i (by omega) (by omega),List.mem_cons]
        have hn : i+1≠j := by omega
        simp [hn]
    rw [hlen,scan_append,hfirst,show a+(j-a)=j by omega,hrest] <;> rfl

theorem count_scan (u : List Bool) (a : ℕ) :
    plusCount u+(PC3072Transfer.positions a u).length=u.length := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih => cases b <;> simp [plusCount,PC3072Transfer.positions,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

def readSpin {n : ℕ} (p : Spin) (s : Config n) (i : ℕ) : Spin :=
  if h : i<n then s ⟨i,h⟩ else p

def bits {n : ℕ} (p z : Spin) (s : Config n) : ℕ→Bool := fun i => decide (readSpin p s i=z)
def word {n : ℕ} (p z : Spin) (s : Config n) : List Letter :=
  slice (fun i => lab p z (readSpin p s i)) 0 n

def rawAmp {n : ℕ} (p z : Spin) (s : Config n) : ℤ := Matrix.trace (wordProduct true (word p z s))

def tower {n : ℕ} (p z : Spin) (k : ℕ) : Config n→ℂ := fun s =>
  if grade p z s=k then (rawAmp p z s : ℂ) else 0

def wave {n : ℕ} (p z : Spin) (phase : ℕ) : Config n→ℂ := fun s =>
  if grade p z s=1 then ∑ i : Fin n, if s i=z then (cosine phase (pos i):ℂ) else 0 else 0

def full {n : ℕ} (p : Spin) : Config n→ℂ := fun s => if s=allPlus p then 1 else 0

theorem bits_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n)) (i : ℕ) (hi : i<n) :
    bits p z (cfg p z S) i=true ↔ (⟨i,hi⟩ : Fin n)∈S := by
  by_cases h : (⟨i,hi⟩ : Fin n)∈S <;> simp [bits,readSpin,cfg,hi,h,hpz]

theorem raw_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n)) :
    rawAmp p z (cfg p z S)=Matrix.trace (rawTransfer 0 (slice (bits p z (cfg p z S)) 0 n)) := by
  have h (a m : ℕ) (hbound : a+m≤n) :
      slice (fun i => lab p z (readSpin p (cfg p z S) i)) a m =
        (slice (bits p z (cfg p z S)) a m).map (fun b => if b then zero else plus) := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
      have ha : a<n := by omega
      simp only [slice,List.map_cons,ih (a+1) (by omega),List.cons.injEq,and_true]
      by_cases hh : (⟨a,ha⟩ : Fin n)∈S <;>
        simp [readSpin,ha,cfg,hh,lab,bits,hpz,Ne.symm hpz]
  rw [raw_word]
  change Matrix.trace (wordProduct true (slice (fun i => lab p z (readSpin p (cfg p z S) i)) 0 n)) =
    Matrix.trace (wordProduct true ((slice (bits p z (cfg p z S)) 0 n).map (fun b => if b then zero else plus)))
  rw [h 0 n (by omega)]

theorem wave_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (phase : ℕ) (i : Fin n) :
    wave p z phase (cfg p z {i})=(cosine phase (pos i):ℂ) := by
  classical
  simp only [wave,grade_cfg p z hpz,Finset.card_singleton,if_true]
  rw [Finset.sum_eq_single i]
  · simp [cfg]
  · intro j hj hji; simp [cfg,hji,hpz]
  · simp

theorem wave_at {n : ℕ} (p z : Spin) (hpz : p≠z) (j : Fin n) :
    wave p z (pos j%2) (cfg p z {j})≠0 := by
  rw [wave_cfg p z hpz]; exact_mod_cast wave_nonzero (pos j)

theorem wave_ratio_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (j k : Fin n) :
    wave p z (pos j%2) (cfg p z {k}) =
      (cosine (pos j) (pos k):ℂ)*wave p z (pos j%2) (cfg p z {j}) := by
  rw [wave_cfg p z hpz,wave_cfg p z hpz]
  exact_mod_cast wave_ratio (pos j) (pos k)

-- The actual registered cyclic embedding, not a translation invariant model.
def sees {n r : ℕ} (t : Fin n) (j : Fin n) : Prop :=
  j ∈ Set.range (blockSite (k := r) t)

def merge {n r : ℕ} (t : Fin n) (hr : r≤n) (a : Config n) (b : Config r) : Config n :=
  (coord t hr).symm (b,(coord t hr a).2)

def cut {n r : ℕ} (t : Fin n) (a : Config n) : Config r := fun u => a (blockSite t u)

theorem merge_inside {n r : ℕ} (t : Fin n) (hr : r≤n) (a : Config n) (b : Config r) (u : Fin r) :
    merge t hr a b (blockSite t u)=b u := by
  have h := congrArg Prod.fst ((coord t hr).apply_symm_apply (b,(coord t hr a).2))
  exact congrFun h u

theorem merge_outside {n r : ℕ} (t : Fin n) (hr : r≤n) (a : Config n) (b : Config r)
    (i : Fin n) (hi : ¬sees (r:=r) t i) : merge t hr a b i=a i := by
  have h := congrArg Prod.snd ((coord t hr).apply_symm_apply (b,(coord t hr a).2))
  exact congrFun h ⟨i,hi⟩

theorem merge_self {n r : ℕ} (t : Fin n) (hr : r≤n) (a : Config n) :
    merge t hr a (cut (r:=r) t a)=a := (coord t hr).symm_apply_apply a

theorem grade_balance {n r : ℕ} (p z : Spin) (t : Fin n) (hr : r≤n)
    (a b : Config n) (v : Config r) (hc : cut (r:=r) t a=cut t b) :
    grade p z (merge t hr a v)+grade p z b=
    grade p z (merge t hr b v)+grade p z a := by
  classical
  unfold grade
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : sees (r:=r) t i
  · obtain ⟨u,rfl⟩ := h
    rw [merge_inside,merge_inside,show a (blockSite t u)=b (blockSite t u) from congrFun hc u]
  · rw [merge_outside t hr a v i h,merge_outside t hr b v i h]; omega

/-- Full official matrix row equals a finite sum over the block fiber. -/
theorem embed_row {n r : ℕ} (t : Fin n) (hr : r≤n) (M : Operator r)
    (v : Config n→ℂ) (a : Config n) :
    (embedBlock t M).mulVec v a = ∑ b : Config r, M (cut t a) b*v (merge t hr a b) := by
  classical
  let e := coord t hr
  have h := PC3072OfficialBridge.embedBlock_mulVec_fiber t hr M v (e a).2 (e a).1
  change (embedBlock t M).mulVec v (e.symm ((e a).1,(e a).2)) =
    ∑ b : Config r, M (cut t a) b * v (merge t hr a b) at h
  rw [show e.symm ((e a).1,(e a).2) = a from e.symm_apply_apply a] at h
  exact h

-- Interior defects cannot meet the wrapped portion of an interval.
def Interior (n r : ℕ) (j : Fin n) : Prop := r<pos j ∧ pos j+r≤n

def Isolated {n : ℕ} (r : ℕ) (S : Finset (Fin n)) : Prop :=
  (∀ j∈S,Interior n r j) ∧
  (∀ j∈S,∀ k∈S,j≠k → pos j+r<pos k ∨ pos k+r<pos j)

theorem sees_interval {n r : ℕ} (t : Fin n) (j : Fin n)
    (h : sees (r:=r) t j) (hi : Interior n r j) :
    t.val+r≤n ∧ t.val≤j.val ∧ j.val<t.val+r := by
  obtain ⟨u,hu⟩ := h
  have hv : (t.val+u.val)%n=j.val := congrArg Fin.val hu
  have ht := t.isLt
  have hU := u.isLt
  have hj := j.isLt
  unfold Interior pos at hi
  by_cases hh : t.val+u.val<n
  · rw [Nat.mod_eq_of_lt hh] at hv
    omega
  · have hlt : t.val+u.val-n<n := by omega
    rw [Nat.mod_eq_sub_mod (by omega : n≤t.val+u.val),Nat.mod_eq_of_lt hlt] at hv
    omega

theorem sees_iff_interval {n r : ℕ} (t : Fin n) (j : Fin n) (ht : t.val+r≤n) :
    sees (r:=r) t j ↔ t.val≤j.val ∧ j.val<t.val+r := by
  constructor
  · rintro ⟨u,hu⟩
    have h := congrArg Fin.val hu
    change (t.val+u.val)%n=j.val at h
    rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)] at h
    have := u.isLt; omega
  · intro h
    refine ⟨⟨j.val-t.val,by omega⟩,?_⟩
    apply Fin.ext
    change (t.val+(j.val-t.val))%n=j.val
    rw [show t.val+(j.val-t.val)=j.val by omega,Nat.mod_eq_of_lt j.isLt]

theorem unique_seen {n r : ℕ} (S : Finset (Fin n)) (hS : Isolated r S)
    (t j k : Fin n) (hj : j∈S) (hk : k∈S) (hj' : sees (r:=r) t j) (hk' : sees (r:=r) t k) : j=k := by
  by_contra hn
  have h₁ := sees_interval t j hj' (hS.1 j hj)
  have h₂ := sees_interval t k hk' (hS.1 k hk)
  have h₃ := hS.2 j hj k hk hn
  unfold pos at h₃
  omega

def move {n : ℕ} (S : Finset (Fin n)) (j k : Fin n) : Finset (Fin n) := insert k (S.erase j)

theorem scan_congr {f g : ℕ→Bool} (a m : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+m → f i=g i) : scan f a m=scan g a m := by
  unfold scan; rw [slice_congr f g a m h]

theorem scan_move {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (hS : Isolated r S) (t j k : Fin n) (hj : j∈S)
    (hsee : sees (r:=r) t j) (hk : sees (r:=r) t k) :
    ∃ l q : List ℕ,
      scan (bits p z (cfg p z S)) 0 n=l++pos j::q ∧
      scan (bits p z (cfg p z (move S j k))) 0 n=l++pos k::q := by
  classical
  have hi := sees_interval t j hsee (hS.1 j hj)
  have hkI := (sees_iff_interval (r:=r) t k hi.1).mp hk
  let f := bits p z (cfg p z S)
  let g := bits p z (cfg p z (move S j k))
  let m := n-(t.val+r)
  have hlen : n=t.val+r+m := by dsimp [m]; omega
  have out (i : ℕ) (hin : i<n) (hout : i < t.val ∨ t.val+r ≤ i) : f i=g i := by
    have hnot : ¬sees (r:=r) t (⟨i,hin⟩ : Fin n) := by
      intro hsee'
      have h := (sees_iff_interval (r:=r) t (⟨i,hin⟩ : Fin n) hi.1).mp hsee'
      change t.val ≤ i ∧ i < t.val+r at h
      omega
    have hnj : (⟨i,hin⟩ : Fin n)≠j := fun h => hnot (h.symm ▸ hsee)
    have hnk : (⟨i,hin⟩ : Fin n)≠k := fun h => hnot (h.symm ▸ hk)
    have hh : (f i=true ↔ g i=true) := by
      change (bits p z (cfg p z S) i=true ↔ bits p z (cfg p z (move S j k)) i=true)
      rw [bits_cfg p z hpz S i hin,bits_cfg p z hpz _ i hin]
      simp [move,hnj,hnk]
    cases hf : f i <;> cases hg : g i <;> simp_all
  have pre : scan f 0 t.val=scan g 0 t.val :=
    scan_congr _ _ (fun i _ h => out i (by omega) (by omega))
  have suf : scan f (t.val+r) m=scan g (t.val+r) m :=
    scan_congr _ _ (fun i hh h => out i (by omega) (by omega))
  have mid₁ : scan f t.val r=[pos j] := by
    apply scan_one f _ _ _ (by unfold pos; omega)
    intro i hlow hhigh
    have hin : i<n := by omega
    let x : Fin n := ⟨i,hin⟩
    have hxs : sees (r:=r) t x := (sees_iff_interval t x hi.1).2 ⟨hlow,hhigh⟩
    change bits p z (cfg p z S) i=true ↔ i+1=pos j
    rw [bits_cfg p z hpz S i hin]
    constructor
    · intro hx
      have he := unique_seen S hS t x j hx hj hxs hsee
      exact congrArg pos he
    · intro he
      have h : x=j := Fin.ext (by change i = j.val; unfold pos at he; omega)
      change x ∈ S
      rwa [h]
  have mid₂ : scan g t.val r=[pos k] := by
    apply scan_one g _ _ _ (by unfold pos; omega)
    intro i hlow hhigh
    have hin : i<n := by omega
    let x : Fin n := ⟨i,hin⟩
    have hxs : sees (r:=r) t x := (sees_iff_interval t x hi.1).2 ⟨hlow,hhigh⟩
    change bits p z (cfg p z (move S j k)) i=true ↔ i+1=pos k
    rw [bits_cfg p z hpz _ i hin]
    have hn : x∉S.erase j := by
      intro hh
      exact (Finset.mem_erase.mp hh).1 (unique_seen S hS t x j (Finset.mem_erase.mp hh).2 hj hxs hsee)
    change x∈insert k (S.erase j) ↔ i+1=pos k
    simp only [Finset.mem_insert,hn,or_false]
    exact ⟨fun h => congrArg pos h,fun h => Fin.ext (by change i = k.val; unfold pos at h; omega)⟩
  have splitScan (b : ℕ→Bool) : scan b 0 n=
      scan b 0 t.val++scan b t.val r++scan b (t.val+r) m := by
    calc
      _ = scan b 0 (t.val+r+m) := congrArg (scan b 0) hlen
      _ = _ := by rw [scan_append b 0 (t.val+r) m,scan_append b 0 t.val r]; simp
  refine ⟨scan f 0 t.val,scan f (t.val+r) m,?_,?_⟩
  · change scan f 0 n=_
    rw [splitScan f,mid₁] <;> simp
  · change scan g 0 n=_
    rw [splitScan g,mid₂,← pre,← suf] <;> simp

/-- The two physical integer-MPS amplitudes, computed from explicit tensors.
    No amplitude or transfer ratio is a hypothesis. -/
theorem raw_move {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (hS : Isolated r S) (t j k : Fin n) (hj : j∈S)
    (hsee : sees (r:=r) t j) (hk : sees (r:=r) t k)
    (heven : n%2=0) (hcount : (scan (bits p z (cfg p z S)) 0 n).length%2=0)
    (hn : rawAmp p z (cfg p z S)≠0) :
    rawAmp p z (cfg p z (move S j k))=cosine (pos j) (pos k)*rawAmp p z (cfg p z S) := by
  obtain ⟨l,q,h₁,h₂⟩ := scan_move p z hpz S hS t j k hj hsee hk
  let u := slice (bits p z (cfg p z S)) 0 n
  let v := slice (bits p z (cfg p z (move S j k))) 0 n
  have hu : u.length=n := slice_length _ _ _
  have hv : v.length=n := slice_length _ _ _
  have hc₁ := count_scan u 0
  have hc₂ := count_scan v 0
  change PC3072Transfer.positions 0 u=l++pos j::q at h₁
  change PC3072Transfer.positions 0 v=l++pos k::q at h₂
  change (PC3072Transfer.positions 0 u).length%2=0 at hcount
  have he : plusCount u%2=0 := by omega
  have hp : plusCount v=plusCount u := by
    rw [h₁] at hc₁; rw [h₂] at hc₂
    simp only [List.length_append,List.length_cons] at hc₁ hc₂
    omega
  rw [raw_cfg p z hpz] at hn
  rw [raw_cfg p z hpz,raw_cfg p z hpz]
  exact raw_defect_replacement u v l q (pos j) (pos k) (by omega) (by omega) he hp h₁ h₂ hn

/-- Nonvanishing from an explicitly enumerated, sorted defect list. -/
theorem raw_nonzero {n : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n)) (xs : List ℕ)
    (hscan : scan (bits p z (cfg p z S)) 0 n=xs) (heven : n%2=0)
    (hlen : xs.length%2=0) (htr : defectTrace xs (decide (n%4=2))≠0) :
    rawAmp p z (cfg p z S)≠0 := by
  let u := slice (bits p z (cfg p z S)) 0 n
  have hu : u.length=n := slice_length _ _ _
  have hc := count_scan u 0
  change PC3072Transfer.positions 0 u=xs at hscan
  rw [hscan] at hc
  have hplus : plusCount u%2=0 := by omega
  rw [raw_cfg p z hpz]
  change Matrix.trace (rawTransfer 0 u)≠0
  rw [raw_trace_even 0 u hplus,transfer_trace u (by omega),hscan,hu]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) htr

-- Compare actual local fibers rather than postulate a normalized row.
theorem cut_none {n r : ℕ} (p z : Spin) (S : Finset (Fin n)) (t : Fin n)
    (hnone : ∀ j∈S,¬sees (r:=r) t j) : cut (r:=r) t (cfg p z S)=cut t (allPlus p) := by
  funext u
  have h : blockSite t u∉S := fun hs => hnone _ hs ⟨u,rfl⟩
  simp [cut,cfg,allPlus,h]

theorem cut_single {n r : ℕ} (p z : Spin) (S : Finset (Fin n)) (hS : Isolated r S)
    (t j : Fin n) (hj : j∈S) (hsee : sees (r:=r) t j) :
    cut (r:=r) t (cfg p z S)=cut t (cfg p z {j}) := by
  funext u
  have h : blockSite t u∈S ↔ blockSite t u=j := by
    exact ⟨fun hx => unique_seen S hS t _ j hx hj ⟨u,rfl⟩ hsee,fun hx => hx.symm ▸ hj⟩
  simp [cut,cfg,h]

theorem merge_move {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (hS : Isolated r S) (t : Fin n) (hr : r≤n) (j k : Fin n) (hj : j∈S)
    (hsee : sees (r:=r) t j) (v : Config r)
    (hv : merge t hr (cfg p z {j}) v=cfg p z {k}) :
    sees (r:=r) t k ∧ merge t hr (cfg p z S) v=cfg p z (move S j k) := by
  classical
  have hk : sees (r:=r) t k := by
    by_contra hn
    have hne : k≠j := fun h => hn (h.symm ▸ hsee)
    have hh := merge_outside t hr (cfg p z {j}) v k hn
    rw [hv] at hh
    simp [cfg,hne,Ne.symm hpz] at hh
  refine ⟨hk,?_⟩
  funext i
  by_cases hi : sees (r:=r) t i
  · obtain ⟨u,rfl⟩ := hi
    have h := congrFun hv (blockSite t u)
    rw [merge_inside] at h
    rw [merge_inside,h]
    have hn : blockSite t u∉S.erase j := by
      intro hh
      exact (Finset.mem_erase.mp hh).1 (unique_seen S hS t _ j (Finset.mem_erase.mp hh).2 hj ⟨u,rfl⟩ hsee)
    simp [cfg,move,hn]
  · have hneJ : i≠j := fun h => hi (h.symm ▸ hsee)
    have hneK : i≠k := fun h => hi (h.symm ▸ hk)
    rw [merge_outside t hr (cfg p z S) v i hi]
    simp [cfg,move,hneJ,hneK]

noncomputable def normRow {n r : ℕ} (t : Fin n) (M : Operator r)
    (v : Config n→ℂ) (s : Config n) : ℂ := (embedBlock t M).mulVec v s / v s

/-- A term seeing no zero has just its all-plus diagonal entry. This works
for any fixed-grade vector, even if the summand does not conserve charge. -/
theorem row_none {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (t : Fin n) (hr : r≤n) (M : Operator r) (v : Config n→ℂ)
    (hweight : ∀ b,grade p z b≠S.card → v b=0)
    (hn : v (cfg p z S)≠0) (hno : ∀ j∈S,¬sees (r:=r) t j) :
    normRow t M v (cfg p z S)=M (allPlus p) (allPlus p) := by
  classical
  let a := cfg p z S
  have hc := cut_none p z S t hno
  have hgrade : grade p z (allPlus (n:=n) p)=0 := by simp [grade,allPlus,d]
  unfold normRow
  rw [embed_row t hr]
  have hz (b : Config r) (hne : b≠cut t a) : v (merge t hr a b)=0 := by
    apply hweight
    intro hg
    have hbal := grade_balance p z t hr a (allPlus p) b hc
    have ha : grade p z a=S.card := grade_cfg p z hpz S
    have he : grade p z (merge t hr (allPlus p) b)=0 := by omega
    have hfull := grade_zero p z _ he
    apply hne
    funext u
    have hh := congrFun hfull (blockSite t u)
    rw [merge_inside] at hh
    exact hh.trans (congrFun hc u).symm
  rw [Finset.sum_eq_single (cut t a)]
  · rw [merge_self,hc]
    change M (allPlus p) (allPlus p)*v a/v a=M (allPlus p) (allPlus p)
    have ha : v a ≠ 0 := hn
    rw [mul_div_assoc, div_self ha, mul_one]
  · intro b hb hne; rw [hz b hne,mul_zero]
  · simp

/-- A term seeing exactly one isolated zero has the same normalized row
as the explicit period-four parity wave at that site. -/
theorem row_one {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (hS : Isolated r S) (t : Fin n) (hr : r≤n) (M : Operator r) (j : Fin n)
    (hj : j∈S) (hsee : sees (r:=r) t j) (heven : n%2=0)
    (hcount : (scan (bits p z (cfg p z S)) 0 n).length%2=0)
    (hn : rawAmp p z (cfg p z S)≠0) :
    normRow t M (tower p z S.card) (cfg p z S)=
      normRow t M (wave p z (pos j%2)) (cfg p z {j}) := by
  classical
  let a := cfg p z S
  let b := cfg p z {j}
  let v := tower (n:=n) p z S.card
  let w := wave (n:=n) p z (pos j%2)
  have hc := cut_single p z S hS t j hj hsee
  have ha : grade p z a=S.card := grade_cfg p z hpz S
  have hb : grade p z b=1 := by simp [b,grade_cfg p z hpz]
  have hv : v a=(rawAmp p z a:ℂ) := by simp [v,tower,ha]
  have hvn : v a≠0 := by rw [hv]; exact_mod_cast hn
  have hwn : w b≠0 := wave_at p z hpz j
  change normRow t M v a=normRow t M w b
  unfold normRow
  rw [embed_row t hr,embed_row t hr,hc,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  have hbal := grade_balance p z t hr a b q hc
  by_cases he : grade p z (merge t hr a q)=S.card
  · have he' : grade p z (merge t hr b q)=1 := by omega
    obtain ⟨k,hk⟩ := grade_one p z hpz _ he'
    obtain ⟨hseeK,hmove⟩ := merge_move p z hpz S hS t hr j k hj hsee q hk
    have hraw := raw_move p z hpz S hS t j k hj hsee hseeK heven hcount hn
    have hrawC : (rawAmp p z (cfg p z (move S j k)):ℂ)=
        (cosine (pos j) (pos k):ℂ)*(rawAmp p z a:ℂ) := by exact_mod_cast hraw
    have h1 : v (merge t hr a q)=(cosine (pos j) (pos k):ℂ)*v a := by
      simp only [v,tower,he,ha,if_true]
      rw [hmove,hrawC]
    have h2 : w (merge t hr b q)=(cosine (pos j) (pos k):ℂ)*w b := by
      rw [hk]; exact wave_ratio_cfg p z hpz j k
    rw [h1,h2]
    field_simp [hvn,hwn] <;> ring
  · have he' : grade p z (merge t hr b q)≠1 := by omega
    simp [v,w,tower,wave,he,he']

section Energy

def fRow {r : ℕ} (p : Spin) (M : Operator r) : ℂ := M (allPlus p) (allPlus p)
def zRow {n r : ℕ} (p z : Spin) (t j : Fin n) (M : Operator r) : ℂ :=
  normRow t M (wave p z (pos j%2)) (cfg p z {j})

def eps {n r : ℕ} (p z : Spin) (h : Fin n→Operator r) (j : Fin n) : ℂ := by
  classical
  exact ∑ t : Fin n, if sees (r:=r) t j then zRow p z t j (h t)-fRow p (h t) else 0

theorem eigen_row_sum {n r : ℕ} (H : Operator n) (h : Fin n→Operator r)
    (hH : H=∑ t : Fin n,embedBlock t (h t)) (v : Config n→ℂ) (s : Config n)
    (E : ℂ) (he : H.mulVec v=E • v) (hn : v s≠0) :
    (∑ t : Fin n,normRow t (h t) v s)=E := by
  classical
  have hrow : (∑ t : Fin n,(embedBlock t (h t)).mulVec v s)=H.mulVec v s := by
    rw [hH]
    simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold normRow
  rw [← Finset.sum_div,hrow,he]
  change E*v s/v s=E
  field_simp [hn]

theorem full_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : r≤n)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (F : ℂ) (he : H.mulVec (full p)=F • full p) :
    F=∑ t : Fin n,fRow p (h t) := by
  classical
  let S : Finset (Fin n) := ∅
  have hs : cfg p z S=allPlus p := by funext i; simp [cfg,S,allPlus]
  have hn : full (n:=n) p (cfg p z S)≠0 := by simp [full,hs]
  have hw (b : Config n) (hb : grade p z b≠S.card) : full p b=0 := by
    have hne : b≠allPlus p := by
      intro hh; subst b; simp [grade,d,allPlus,S] at hb
    simp [full,hne]
  rw [← eigen_row_sum H h hH (full p) (cfg p z S) F he hn]
  apply Finset.sum_congr rfl
  intro t ht
  exact row_none p z hpz S t hr (h t) (full p) hw hn (by simp [S])

theorem wave_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : r≤n)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (j : Fin n) (E : ℂ) (he : H.mulVec (wave p z (pos j%2))=E • wave p z (pos j%2)) :
    E=(∑ t : Fin n,fRow p (h t))+eps p z h j := by
  classical
  let v := wave (n:=n) p z (pos j%2)
  let S : Finset (Fin n) := {j}
  have hn : v (cfg p z S)≠0 := wave_at p z hpz j
  have hw (b : Config n) (hb : grade p z b≠S.card) : v b=0 := by
    have hb' : grade p z b≠1 := by simpa [S] using hb
    simp [v,wave,hb']
  rw [← eigen_row_sum H h hH v (cfg p z S) E he hn,eps,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hsee : sees (r:=r) t j
  · simp only [hsee,if_true,zRow]; change normRow t (h t) v (cfg p z S)=_
    ring
  · rw [if_neg hsee,add_zero]
    exact row_none p z hpz S t hr (h t) v hw hn (by simpa [S] using hsee)

/-- Finite sum of actual embedded matrix rows. The one-defect row equality
is derived above from explicit states and the transfer matrices. -/
theorem isolated_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : r≤n)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (S : Finset (Fin n)) (hS : Isolated r S) (heven : n%2=0)
    (hcount : (scan (bits p z (cfg p z S)) 0 n).length%2=0)
    (hn : rawAmp p z (cfg p z S)≠0) (E : ℂ)
    (he : H.mulVec (tower p z S.card)=E • tower p z S.card) :
    E=(∑ t : Fin n,fRow p (h t))+∑ j∈S,eps p z h j := by
  classical
  let v := tower (n:=n) p z S.card
  have hbase : v (cfg p z S)≠0 := by
    simp only [v,tower,grade_cfg p z hpz,if_true]
    exact_mod_cast hn
  have hweight (b : Config n) (hb : grade p z b≠S.card) : v b=0 := by simp [v,tower,hb]
  have hrow (t : Fin n) : normRow t (h t) v (cfg p z S)=
      fRow p (h t)+∑ j∈S,if sees (r:=r) t j then zRow p z t j (h t)-fRow p (h t) else 0 := by
    by_cases hx : ∃ j∈S,sees (r:=r) t j
    · obtain ⟨j,hj,hsee⟩ := hx
      have hsum : (∑ k∈S,if sees (r:=r) t k then zRow p z t k (h t)-fRow p (h t) else 0)=
          zRow p z t j (h t)-fRow p (h t) := by
        rw [Finset.sum_eq_single j]
        · simp [hsee]
        · intro k hk hne
          have hnsee : ¬sees (r:=r) t k := fun hs => hne (unique_seen S hS t k j hk hj hs hsee)
          simp [hnsee]
        · intro hnot; exact (hnot hj).elim
      rw [hsum,row_one p z hpz S hS t hr (h t) j hj hsee heven hcount hn]
      unfold zRow; ring
    · have hh (j : Fin n) (hj : j∈S) : ¬sees (r:=r) t j := fun hsee => hx ⟨j,hj,hsee⟩
      rw [row_none p z hpz S t hr (h t) v hweight hbase hh]
      have hz : (∑ j∈S,if sees (r:=r) t j then zRow p z t j (h t)-fRow p (h t) else 0)=0 := by
        apply Finset.sum_eq_zero; intro j hj; simp [hh j hj]
      rw [hz,add_zero]
      rfl
  calc
    E = ∑ t : Fin n,normRow t (h t) v (cfg p z S) := (eigen_row_sum H h hH v _ E he hbase).symm
    _ = ∑ t : Fin n,(fRow p (h t)+∑ j∈S,if sees (r:=r) t j then zRow p z t j (h t)-fRow p (h t) else 0) := Finset.sum_congr rfl (fun t _ => hrow t)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_comm] <;> rfl

-- Convert finite ordered tests into the full-chain state coordinates.
theorem pos_inj {n : ℕ} {i j : Fin n} (h : pos i=pos j) : i=j := by
  apply Fin.ext; unfold pos at h; omega

theorem list_nodup {n : ℕ} (xs : List (Fin n)) (h : xs.Pairwise (fun i j => pos i<pos j)) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    apply List.nodup_cons.mpr
    exact ⟨fun hm => (Nat.lt_irrefl _ (ha j hm)),ih hb⟩

theorem list_sep {n r : ℕ} (xs : List (Fin n))
    (h : xs.Pairwise (fun j k => pos j+r<pos k)) :
    ∀ j∈xs,∀ k∈xs,j≠k → pos j+r<pos k ∨ pos k+r<pos j := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    intro j hj k hk hne
    rcases List.mem_cons.mp hj with ej|hj'
    · rcases List.mem_cons.mp hk with ek|hk'
      · exact (hne (ej.trans ek.symm)).elim
      · exact Or.inl (ej.symm ▸ ha k hk')
    · rcases List.mem_cons.mp hk with ek|hk'
      · exact Or.inr (ek.symm ▸ ha j hj')
      · exact ih hb j hj' k hk' hne

theorem scan_test {n : ℕ} (p z : Spin) (hpz : p≠z) (xs : List (Fin n))
    (hs : xs.Pairwise (fun j k => pos j<pos k)) :
    scan (bits p z (cfg p z xs.toFinset)) 0 n=xs.map pos := by
  apply scan_exact
  · simpa only [List.pairwise_map] using hs
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    unfold pos; have := k.isLt; omega
  · intro i hi hn
    rw [bits_cfg p z hpz xs.toFinset i (by omega)]
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · intro h; exact ⟨⟨i,by omega⟩,h,rfl⟩
    · rintro ⟨k,hk,he⟩
      have e : k=(⟨i,by omega⟩ : Fin n) := pos_inj he
      simpa [e] using hk

theorem test_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : r≤n)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (xs : List (Fin n)) (hsep : xs.Pairwise (fun j k => pos j+r<pos k))
    (hinterior : ∀ j∈xs,Interior n r j) (heven : n%2=0) (hk : xs.length%2=0)
    (htr : defectTrace (xs.map pos) (decide (n%4=2))≠0) (E : ℂ)
    (he : H.mulVec (tower p z xs.length)=E • tower p z xs.length) :
    E=(∑ t : Fin n,fRow p (h t))+∑ j∈xs.toFinset,eps p z h j := by
  classical
  have hs : xs.Pairwise (fun j k => pos j<pos k) := hsep.imp (by intro a b hab; omega)
  have hc : xs.toFinset.card=xs.length := List.toFinset_card_of_nodup (list_nodup xs hs)
  have hiso : Isolated r xs.toFinset := by
    constructor
    · intro j hj; exact hinterior j (List.mem_toFinset.mp hj)
    · intro j hj k hk hne
      exact list_sep xs hsep j (List.mem_toFinset.mp hj) k (List.mem_toFinset.mp hk) hne
  have hscan := scan_test p z hpz xs hs
  have hn := raw_nonzero p z hpz xs.toFinset (xs.map pos) hscan heven (by simpa using hk) htr
  apply isolated_energy p z hpz hr H h hH xs.toFinset hiso heven
  · rw [hscan,List.length_map]; exact hk
  · exact hn
  · rw [hc]; exact he

/-- The same sufficient size bound as PROOF.md §4; no change to the target. -/
def slotSite (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i : Fin 4) (b : Bool) : Fin n :=
  ⟨slot r i.val b-1,by have := slot_interior n r i.val b i.isLt hr hL; omega⟩

theorem pos_slot (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i : Fin 4) (b : Bool) :
    pos (slotSite n r hr hL i b)=slot r i.val b := by
  have := slot_interior n r i.val b i.isLt hr hL
  simp only [pos,slotSite]; omega

theorem slot_site_interior (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i : Fin 4) (b : Bool) :
    Interior n r (slotSite n r hr hL i b) := by
  unfold Interior; rw [pos_slot]
  have := slot_interior n r i.val b i.isLt hr hL; omega

theorem slot_site_sep (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i k : Fin 4) (a b : Bool) (hi : i<k) :
    pos (slotSite n r hr hL i a)+r<pos (slotSite n r hr hL k b) := by
  rw [pos_slot,pos_slot]
  exact slot_separated r i.val k.val a b hi

theorem slot_site_parity (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i : Fin 4) (b : Bool) :
    pos (slotSite n r hr hL i b)%2=if b then 1 else 0 := by
  rw [pos_slot]; exact slot_parity r i.val b

theorem pair_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (heven : n%2=0)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (i k : Fin 4) (a b : Bool) (hi : i<k)
    (hpar : xor a b=decide (n%4=2)) (E : ℂ)
    (he : H.mulVec (tower p z 2)=E • tower p z 2) :
    E=(∑ t : Fin n,fRow p (h t))+eps p z h (slotSite n r hr hL i a)+eps p z h (slotSite n r hr hL k b) := by
  classical
  let j := slotSite n r hr hL i a
  let l := slotSite n r hr hL k b
  have hs : pos j+r<pos l := slot_site_sep n r hr hL i k a b hi
  have hn : j≠l := by intro h; rw [h] at hs; omega
  have htr : defectTrace [pos j,pos l] (decide (n%4=2))≠0 := by
    apply (PC3072Transfer.defect_trace_nonzero _ _).2
    have hj := slot_site_parity n r hr hL i a
    have hl := slot_site_parity n r hr hL k b
    change pos j%2=if a then 1 else 0 at hj
    change pos l%2=if b then 1 else 0 at hl
    cases a <;> cases b <;> simp_all [PC3072Transfer.parity,PC3072Transfer.countParity]
  have htst := test_energy p z hpz hrn H h hH [j,l]
    (by simp [hs]) (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl <;> apply slot_site_interior)
    heven (by simp) (by simpa only [List.map_cons,List.map_nil] using htr) E he
  change E = _ + eps p z h j + eps p z h l
  rw [htst]
  have hh : [j,l].toFinset = ({j,l} : Finset (Fin n)) := by
    ext x; simp
  rw [hh, Finset.sum_insert (by simpa using hn), Finset.sum_singleton]
  ring

theorem quad_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (heven : n%2=0)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (a b c d' : Bool) (hpar : xor a (xor b (xor c d'))=decide (n%4=2)) (E : ℂ)
    (he : H.mulVec (tower p z 4)=E • tower p z 4) :
    E=(∑ t : Fin n,fRow p (h t))+eps p z h (slotSite n r hr hL 0 a)+eps p z h (slotSite n r hr hL 1 b)+
      eps p z h (slotSite n r hr hL 2 c)+eps p z h (slotSite n r hr hL 3 d') := by
  classical
  let j := slotSite n r hr hL 0 a
  let k := slotSite n r hr hL 1 b
  let l := slotSite n r hr hL 2 c
  let m := slotSite n r hr hL 3 d'
  have h01 : pos j+r<pos k := slot_site_sep n r hr hL 0 1 a b (by decide)
  have h02 : pos j+r<pos l := slot_site_sep n r hr hL 0 2 a c (by decide)
  have h03 : pos j+r<pos m := slot_site_sep n r hr hL 0 3 a d' (by decide)
  have h12 : pos k+r<pos l := slot_site_sep n r hr hL 1 2 b c (by decide)
  have h13 : pos k+r<pos m := slot_site_sep n r hr hL 1 3 b d' (by decide)
  have h23 : pos l+r<pos m := slot_site_sep n r hr hL 2 3 c d' (by decide)
  have ne01 : j≠k := by intro hh; rw [hh] at h01; omega
  have ne02 : j≠l := by intro hh; rw [hh] at h02; omega
  have ne03 : j≠m := by intro hh; rw [hh] at h03; omega
  have ne12 : k≠l := by intro hh; rw [hh] at h12; omega
  have ne13 : k≠m := by intro hh; rw [hh] at h13; omega
  have ne23 : l≠m := by intro hh; rw [hh] at h23; omega
  have htr : defectTrace [pos j,pos k,pos l,pos m] (decide (n%4=2))≠0 := by
    apply (PC3072Transfer.defect_trace_nonzero _ _).2
    have hj : pos j%2=if a then 1 else 0 := slot_site_parity n r hr hL 0 a
    have hk : pos k%2=if b then 1 else 0 := slot_site_parity n r hr hL 1 b
    have hl : pos l%2=if c then 1 else 0 := slot_site_parity n r hr hL 2 c
    have hm : pos m%2=if d' then 1 else 0 := slot_site_parity n r hr hL 3 d'
    cases a <;> cases b <;> cases c <;> cases d' <;>
      simp_all [PC3072Transfer.parity,PC3072Transfer.countParity]
  have hh := test_energy p z hpz hrn H h hH [j,k,l,m]
    (by simp [h01,h02,h03,h12,h13,h23])
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl <;> apply slot_site_interior)
    heven (by simp) (by simpa only [List.map_cons,List.map_nil] using htr) E he
  change E = _ + eps p z h j + eps p z h k + eps p z h l + eps p z h m
  rw [hh]
  have hh' : [j,k,l,m].toFinset = ({j,k,l,m} : Finset (Fin n)) := by
    ext x; simp
  rw [hh', Finset.sum_insert (by simp [ne01,ne02,ne03]),
    Finset.sum_insert (by simp [ne12,ne13]), Finset.sum_insert (by simpa using ne23),
    Finset.sum_singleton]
  ring

/-- §5, L = 0 mod 4. The only inputs from the already established
common-weight theorem are the full, two-defect and both wave eigenvalue
identities, on the explicit official configuration vectors. -/
theorem official_extra_midpoint {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (h4 : n%4=0) (H : Operator n)
    (hlocal : IsLocal Boundary.periodic r H) (F Eone Etwo : ℂ)
    (hF : H.mulVec (full p)=F • full p)
    (hW : ∀ q : ℕ,q<2 → H.mulVec (wave p z q)=Eone • wave p z q)
    (hT : H.mulVec (tower p z 2)=Etwo • tower p z 2) : Eone=(F+Etwo)/2 := by
  obtain ⟨h,hh,hsum⟩ := hlocal
  let j := slotSite n r hr hL 0 false
  let k := slotSite n r hr hL 1 false
  have hf := full_energy p z hpz hrn H h hsum F hF
  have hj := wave_energy p z hpz hrn H h hsum j Eone (hW _ (by omega))
  have hk := wave_energy p z hpz hrn H h hsum k Eone (hW _ (by omega))
  have ht := pair_energy p z hpz hr hrn hL (by omega) H h hsum 0 1 false false (by decide) (by simp [h4]) Etwo hT
  change Etwo=(∑ t : Fin n,fRow p (h t))+eps p z h j+eps p z h k at ht
  rw [← hf] at hj hk ht
  exact extra_midpoint F Eone Etwo (eps p z h j) (eps p z h k) (by linear_combination -hj) (by linear_combination -hk) ht

/-- §5, L = 2 mod 4. Six actual finite-chain row evaluations; no wave
is assumed to be an eigenstate in this case. -/
theorem official_extra_extrapolation {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (h4 : n%4=2) (H : Operator n)
    (hlocal : IsLocal Boundary.periodic r H) (F Etwo Efour : ℂ)
    (hF : H.mulVec (full p)=F • full p)
    (hT : H.mulVec (tower p z 2)=Etwo • tower p z 2)
    (hU : H.mulVec (tower p z 4)=Efour • tower p z 4) : F=2*Etwo-Efour := by
  obtain ⟨h,hh,hsum⟩ := hlocal
  have he : n%2=0 := by omega
  let e (i : Fin 4) := eps p z h (slotSite n r hr hL i false)
  let o (i : Fin 4) := eps p z h (slotSite n r hr hL i true)
  have hf := full_energy p z hpz hrn H h hsum F hF
  have p0 := pair_energy p z hpz hr hrn hL he H h hsum 0 1 false true (by decide) (by simp [h4]) Etwo hT
  have p1 := pair_energy p z hpz hr hrn hL he H h hsum 1 2 false true (by decide) (by simp [h4]) Etwo hT
  have p2 := pair_energy p z hpz hr hrn hL he H h hsum 2 3 false true (by decide) (by simp [h4]) Etwo hT
  have p3 := pair_energy p z hpz hr hrn hL he H h hsum 0 3 true false (by decide) (by simp [h4]) Etwo hT
  have q0 := quad_energy p z hpz hr hrn hL he H h hsum false false false true (by simp [h4]) Efour hU
  have q1 := quad_energy p z hpz hr hrn hL he H h hsum true true true false (by simp [h4]) Efour hU
  rw [← hf] at p0 p1 p2 p3 q0 q1
  exact extra_extrapolation F Etwo Efour (e 0) (e 1) (e 2) (e 3) (o 0) (o 1) (o 2) (o 3)
    p0 p1 p2 (by linear_combination p3) q0 q1


/-- The physical magnetic weight is n minus the grade used for the
coefficient projection. The three on-site values are the literal spinZ
constructor identities, not assumptions on many-body amplitudes. -/
theorem magnetic_grade {n : ℕ} (p z : Spin) (hpz : p≠z)
    (hp : spinZ p=1) (hz : spinZ z=0)
    (hm : ∀ x : Spin,x≠p → x≠z → spinZ x=(-1:ℂ)) (a : Config n) :
    (∑ i : Fin n,spinZ (a i))=(n:ℂ)-(grade p z a:ℂ) := by
  classical
  have h (i : Fin n) : spinZ (a i)=1-(d p z (a i):ℂ) := by
    by_cases hP : a i=p
    · simp [d,hP,hp]
    · by_cases hZ : a i=z
      · simp [d,hP,hZ,hz,Ne.symm hpz]
      · norm_num [d,hP,hZ,hm _ hP hZ]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp [grade,Nat.cast_sum]

-- Official EuclideanSpace states, defined by their explicit amplitudes.
-- These names are new in this module; they do not guess BoBo's newer names.
abbrev fullState {n : ℕ} (p : Spin) : State n := WithLp.toLp 2 (full p)
abbrev waveState {n : ℕ} (p z : Spin) (q : ℕ) : State n := WithLp.toLp 2 (wave p z q)
abbrev towerState {n : ℕ} (p z : Spin) (k : ℕ) : State n := WithLp.toLp 2 (tower p z k)

theorem official_extra_midpoint_state {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (h4 : n%4=0) (H : Operator n)
    (hlocal : IsLocal Boundary.periodic r H) (F Eone Etwo : ℂ)
    (hF : H.mulVec (fullState p).ofLp=F • (fullState p).ofLp)
    (hW : ∀ q : ℕ,q<2 → H.mulVec (waveState p z q).ofLp=Eone • (waveState p z q).ofLp)
    (hT : H.mulVec (towerState p z 2).ofLp=Etwo • (towerState p z 2).ofLp) :
    Eone=(F+Etwo)/2 :=
  official_extra_midpoint p z hpz hr hrn hL h4 H hlocal F Eone Etwo hF hW hT

theorem official_extra_extrapolation_state {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (h4 : n%4=2) (H : Operator n)
    (hlocal : IsLocal Boundary.periodic r H) (F Etwo Efour : ℂ)
    (hF : H.mulVec (fullState p).ofLp=F • (fullState p).ofLp)
    (hT : H.mulVec (towerState p z 2).ofLp=Etwo • (towerState p z 2).ofLp)
    (hU : H.mulVec (towerState p z 4).ofLp=Efour • (towerState p z 4).ofLp) :
    F=2*Etwo-Efour :=
  official_extra_extrapolation p z hpz hr hrn hL h4 H hlocal F Etwo Efour hF hT hU

end Energy
end
#print axioms embed_row
#print axioms raw_move
#print axioms row_one
#print axioms isolated_energy
#print axioms official_extra_midpoint
#print axioms official_extra_extrapolation
#print axioms magnetic_grade
#print axioms official_extra_midpoint_state
#print axioms official_extra_extrapolation_state
end PC3072OfficialExtra
