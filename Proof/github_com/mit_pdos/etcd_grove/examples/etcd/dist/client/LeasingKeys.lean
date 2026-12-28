/- The leasing workload's keys (`examples/etcd/dist/client/leasing.go`, #102 item 14): `"ld/" + l + "/" + r`, one for each
loop `l` and round `r`, all different, none under the leasing prefix `"le/"`; and what is held for each of them, dealt out
to the loops and rounds. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeasingWorkOwner
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.Defs
public import Proof.strconv.FormatIntDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI client leasing

/-- A non-negative int's decimal digits. -/
def ldNum (n : Nat) : GoString := internal.strconv.fmtInt (W64 (n : Int)) (W64 10)

theorem ldNum_uint {n : Nat} (h : n < 2 ^ 63) : ldNum n = internal.strconv.fmtUint (W64 (n : Int)) (W64 10) := by
  unfold ldNum internal.strconv.fmtInt
  rw [ite_eq_right (by word)]

theorem ldNum_noSlash {n : Nat} (h : n < 2 ^ 63) : ∀ b ∈ ldNum n, b ≠ W8 47 := by
  intro b hb he
  rw [ldNum_uint h] at hb
  have := github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.fmtUint10_digits _ b hb
  subst he
  unfold github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.isDigit at this
  revert this; decide

theorem ldNum_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : ldNum a = ldNum b) : a = b := by
  rw [ldNum_uint ha, ldNum_uint hb] at h
  have := github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.fmtUint10_inj h
  have h1 : uint.Z (W64 (a : Int)) = uint.Z (W64 (b : Int)) := by rw [this]
  word

theorem ldNum_of {l : w64} (h : 0 ≤ sint.Z l) : internal.strconv.fmtInt l (W64 10) = ldNum (sint.Z l).toNat := by
  unfold ldNum
  rw [show W64 (((sint.Z l).toNat : Nat) : Int) = l by word]

/-- The key of the loop `l`'s round `r`. -/
def ldKey (l r : Nat) : GoString := go!"ld/" ++ ldNum l ++ go!"/" ++ ldNum r

/-- Two strings split at their first `/`. -/
theorem split_slash {a b a' b' : GoString} (ha : ∀ x ∈ a, x ≠ W8 47) (ha' : ∀ x ∈ a', x ≠ W8 47)
    (h : a ++ W8 47 :: b = a' ++ W8 47 :: b') : a = a' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simpa using h
    | cons c a' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (ha' c (by simp))
  | cons c a ih =>
    cases a' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (ha c (by simp))
    | cons c' a' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih (fun x hx => ha x (by simp [hx])) (fun x hx => ha' x (by simp [hx])) h.2
      exact ⟨by rw [h.1, h1], h2⟩

theorem ldKey_inj {l r l' r' : Nat} (hl : l < 2 ^ 63) (hr : r < 2 ^ 63) (hl' : l' < 2 ^ 63) (hr' : r' < 2 ^ 63)
    (h : ldKey l r = ldKey l' r') : l = l' ∧ r = r' := by
  unfold ldKey at h
  simp only [List.append_assoc] at h
  have h' := List.append_cancel_left h
  obtain ⟨h1, h2⟩ := split_slash (ldNum_noSlash hl) (ldNum_noSlash hl') h'
  exact ⟨ldNum_inj hl hl' h1, ldNum_inj hr hr' h2⟩

theorem ldKey_len (l r : Nat) : (ldKey l r).length ≤ 2 ^ 20 := by
  have h1 := fmtInt_length_le (W64 (l : Int)) (W64 10)
  have h2 := fmtInt_length_le (W64 (r : Int)) (W64 10)
  have h1' : (ldNum l).length ≤ 66 := h1
  have h2' : (ldNum r).length ≤ 66 := h2
  simp only [ldKey, List.length_append, List.length_cons, List.length_nil]
  omega

/-- No key of the workload's is a lease record. -/
theorem ldKey_data (l r : Nat) : LeasingDataKey lwPfx (ldKey l r) := by
  unfold LeasingDataKey
  rintro ⟨t, ht⟩
  have := congrArg (fun s : GoString => s[1]?) ht
  revert this
  simp [ldKey, lwPfx]

/-- One loop's keys. -/
def ldRow (R l : Nat) : List GoString := (List.range R).map (ldKey l)

/-- All of them. -/
def ldKeys (L R : Nat) : List GoString := (List.range L).flatMap (ldRow R)

theorem ldKeys_mem {L R : Nat} {k : GoString} : k ∈ ldKeys L R ↔ ∃ l < L, ∃ r < R, ldKey l r = k := by
  simp [ldKeys, ldRow]

theorem ldKeys_nodup {L R : Nat} (hL : L ≤ 2 ^ 63) (hR : R ≤ 2 ^ 63) : (ldKeys L R).Nodup := by
  unfold ldKeys List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun l hl => ?_, ?_⟩
  · unfold ldRow
    rw [List.mem_range] at hl
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := R))
    intro r r' hr hr' hne h
    rw [List.mem_range] at hr hr'
    exact hne (ldKey_inj (by omega) (by omega) (by omega) (by omega) h).2
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := L))
    intro l l' hl hl' hne k hk k' hk' h
    rw [List.mem_range] at hl hl'
    simp only [ldRow, List.mem_map, List.mem_range] at hk hk'
    obtain ⟨r, hr, rfl⟩ := hk
    obtain ⟨r', hr', rfl⟩ := hk'
    exact hne (ldKey_inj (by omega) (by omega) (by omega) (by omega) h).1

/-! ## What is held for each key -/

section deal
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

private theorem deal_one {P : GoString → IProp GF} {k : GoString} : ∀ {l : List GoString}, k ∈ l → l.Nodup →
    (P k ⊢ [∗list] x ∈ l, if lwOnly k x = true then P x else iprop(True)) := by
  have none : ∀ l : List GoString, k ∉ l → ⊢ [∗list] x ∈ l, if lwOnly k x = true then P x else iprop(True) := by
    intro l
    induction l with
    | nil => intro _; iapply BigSepL.bigSepL_nil.2; iempintro
    | cons x l ih =>
      intro h
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · rw [ite_eq_right (by simp only [lwOnly, decide_eq_true_eq]; rintro rfl; exact h (by simp))]; itrivial
      · iapply ih (fun hk => h (by simp [hk]))
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x l ih =>
    intro h hd
    obtain ⟨hx, hd⟩ := List.nodup_cons.1 hd
    iintro H
    iapply BigSepL.bigSepL_cons.2
    by_cases e : x = k
    · subst e
      isplitl [H]
      · rw [ite_eq_left (by simp [lwOnly])]; iexact H
      · iapply none l hx
    · isplitl []
      · rw [ite_eq_right (by simp [lwOnly, e])]; itrivial
      · iapply ih ((List.mem_cons.1 h).resolve_left (Ne.symm e)) hd $$ H

/-- All the tokens of a leasing KV, dealt key by key. -/
theorem leasingToks_deal (γ : LeasingNames) (F : GoString → Option LeaseVal) (hd : γ.keys.Nodup) :
    leasingToks (GF := GF) γ (fun _ => true) F ⊢ [∗list] k ∈ γ.keys, leasingToks γ (lwOnly k) F := by
  unfold leasingToks
  refine BigSepL.bigSepL_mono fun {i k} hk => ?_
  simp only [↓reduceIte]
  exact deal_one (P := fun x => iprop(x ↪[γ.km] F x)) (List.mem_of_getElem? hk) hd

/-- What a round takes for its key: the ledger's holder and both leasing KVs' tokens. -/
def lwItem [EtcdModel GF] (ℓ : LeaseLedger) (γ1 γ2 : LeasingNames) (k : GoString) : IProp GF :=
  iprop(leaseHolder ℓ k 1 ∗ lwOwns γ1 k 1 ∗ leasingToks γ2 (lwOnly k) (fun _ => none))

theorem lwItems_deal [EtcdModel GF] (ℓ : LeaseLedger) (γ1 γ2 : LeasingNames) (L R : Nat) (hL : L ≤ 2 ^ 63)
    (hR : R ≤ 2 ^ 63) (h1 : γ1.keys = ldKeys L R) (h2 : γ2.keys = ldKeys L R) :
    leaseHolders ℓ ((ldKeys L R).map fun k => (k, 1)) ∗ leasingToks γ1 (fun _ => true) (fun _ => none) ∗
      leasingToks γ2 (fun _ => true) (fun _ => none) ∗ etcdReached (W64 1) ⊢
      [∗list] l ∈ List.range' 0 L, [∗list] r ∈ List.range' 0 R, lwItem (GF := GF) ℓ γ1 γ2 (ldKey l r) := by
  iintro ⟨Hh, H1, H2, #Hr⟩
  have hd := ldKeys_nodup hL hR
  ihave H1 := leasingToks_deal γ1 _ (by rw [h1]; exact hd) $$ H1
  ihave H2 := leasingToks_deal γ2 _ (by rw [h2]; exact hd) $$ H2
  rw [h1, h2]
  iunfold leaseHolders at Hh
  rw [BigSepL.bigSepL_map]
  ihave H : ([∗list] k ∈ ldKeys L R, lwItem (GF := GF) ℓ γ1 γ2 k) $$ [Hh H1 H2]
  · ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [$Hh $H1]
    ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [$H $H2]
    iapply BigSepL.bigSepL_impl $$ H
    iintro !> %i %k %hk ⟨⟨Hh, H1⟩, H2⟩
    unfold lwItem lwOwns
    iframe Hh H2
    iexists (fun _ => none)
    iframe H1
    isplitr
    · iapply tokExact_none
    isplitr
    · iexact Hr
    ipureintro; exact ⟨by decide, fun w h => by cases h⟩
  unfold ldKeys at *
  rw [BigSepL.bigSepL_flatMap] at *
  simp only [ldRow, BigSepL.bigSepL_map, List.range_eq_range'] at *
  iexact H

end deal

end etcd_dist_client
end EtcdGrove
end Perennial
