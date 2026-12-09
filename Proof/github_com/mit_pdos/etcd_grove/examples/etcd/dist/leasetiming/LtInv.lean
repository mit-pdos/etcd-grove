/-
Lean-first (no Rocq counterpart).

# The lease-timing nodes' slot update `ltUpd` and the pending-writes invariant `ltCtx` (#90, P3)

`notes/lease-timing-scw-proof.md`, "The invariant `ltInv`" and "Phase 5". The orchestrator's side of the node service:

- **The base** `Base` (`GoString → GoString`, the values of the workload's keys as the cluster's KV holds them) is a
  ghost variable at `γ.b` (`ltBase γ st`: its history of writes `w`, `st = baseOf w`), half in the invariant and half
  the nodes' (their KV-side invariant ties it to the KV: `leasetiming.Node`'s, not written yet).
- **The slot update** `ltUpd γ Eop i Φ`: the node's linearization point of `i`, an atomic update (`ltLin`) from
  `⊤ ∖ Eop` to `∅` over the base, committed with the output `o` the node answers and the base after it
  (`baseStep st i o st'`: a Get reads `st i.Key` or answers unknown and keeps the base; a Put whose event is
  `EvApplied` sets the key; every other operation keeps the base; every output's encoding fits a slice), giving `Φ o`.
  A write's is committed at most once; a read's is persistent (`□`), fired any number of times.
- **The invariant** `ltCtx γ` (at `ltCtxN`, in `ltN`): the other half of lintest's model history (`ltLib γ s`, the
  library state: `h` with `ltRun h = some s`), the base's other half, and the authority of the **pending tokens**
  (`ltPendTok γ n (k, v)`: a Put of `v` to `k` committed as unknown whose update has not fired), with `LtOk`: for every
  key `k`, the tokens' values of `k` and the base's value of `k` when it is not the register's `cur` are a
  sub-multiset of the register's `pend` (R1).
- **The choice** `lt_choice` (remote's `pend_choice` for this service): from lintest's update for `i` and `Do`'s
  prophecy, a slot update that commits lintest's update at the node's firing with the node's output when its bytes
  are the prophesied answer's (a read: at the first such firing; a write: otherwise with the unknown output, as a
  pending write the firing's base step keeps), or, when no answer will come, a commit with the unknown output now
  (a Put: a pending token, which its update consumes; `ltTokFire`) and an update with no result.
- **`ltDo_law`**: `ltDo.law` (`RunLaw.lean`) at `ltUpd γ Eop`, `ltLib γ`, `Eapp = Eop ∪ ltN`, the per-call resource
  `ltCtx γ ∗ budUnits a readTries`, from `remote`'s `Do.spec_svc`.

What `Node` needs (its op specs, `CacheOp`/`WriterOp`): to fire `ltUpd γ Eop i Φ` at its KV commit (or, for a cached
read, at its clock read), with the base's other half in its own invariant tied to the KV (R2's KV disjunct: an owned
entry's value is the base's, or its promise has passed), `Eop` covering the namespaces it holds open then.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunLaw
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Do
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Pend

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- The base: every key's value in the KV (`""` if none). -/
abbrev Base := GoString → GoString

/-- `st` with `k` set to `v`. -/
def setB (st : Base) (k v : GoString) : Base := fun k' => if k' = k then v else st k'

/-- The register keys: `Gen`'s at `Run`'s prefix and key count (`ltKeys "lt/" 3`). The slot update is over these
only (`ltUpd`'s key fact). -/
def ltRegKeys : List GoString := ltKeys go!"lt/" (W64 3)

/-- **An input the slot update is for**: its key is a register key and its value at most 256 bytes (`Gen`'s), so that
its Put fits a request and the value it leaves fits a reply (`ltUpd`'s fact). -/
def ltInOk (i : Input) : Prop := i.Key' ∈ ltRegKeys ∧ i.Val'.length ≤ 256

/-- The base a history of writes reaches. -/
def baseOf (w : List (GoString × GoString)) : Base :=
  w.foldl (fun st p => setB st p.1 p.2) (fun _ => [])

/-- **The base's step** at the node's linearization point of `i`, answering `o` (see the file header). -/
def baseStep (st : Base) (i : Input) (o : Output) (st' : Base) : Prop :=
  (outputBytes o).length < 2 ^ 63 ∧
  (if i.Kind' = W64 0 then st' = st ∧ (o.Unknown' = true ∨ o.Val' = st i.Key')
   else if i.Kind' = W64 1 ∧ o.Ev' = W64 4 then st' = setB st i.Key' i.Val'
   else st' = st)

/-- lintest's model run over a history of steps. -/
def ltRun (h : List (Input × Output)) : Option LtSt :=
  h.foldl (fun so p => so.bind (fun s => ltStep s p.1 p.2)) (some ltInit)

theorem ltRun_snoc (h : List (Input × Output)) (p : Input × Output) :
    ltRun (h ++ [p]) = (ltRun h).bind (fun s => ltStep s p.1 p.2) := by
  unfold ltRun; rw [List.foldl_append]; rfl

/-- The pending tokens' values of key `k`. -/
def tokVals (M : GMap Nat (GoString × GoString)) (k : GoString) : List GoString :=
  ((pendIns M).filter (fun p => decide (p.1 = k))).map Prod.snd

/-- The base's value of `k`, when the register's `cur` is not it. -/
def extraV (st : Base) (s : LtSt) (k : GoString) : List GoString :=
  if st k = (s k).cur then [] else [st k]

/-- **R1** (see the file header). -/
structure LtOk (s : LtSt) (st : Base) (M : GMap Nat (GoString × GoString)) (nx : Nat) : Prop where
  fresh : ∀ n, nx ≤ n → M !! n = none
  sub : ∀ k, (tokVals M k ++ extraV st s k).Subperm (s k).pend

theorem ltOk_init : LtOk ltInit (baseOf []) (∅ : GMap Nat (GoString × GoString)) 0 :=
  ⟨fun _ _ => rfl, fun k => by
    simp [tokVals, pendIns, extraV, baseOf, ltInit, Reg.init]⟩

theorem withoutL_perm (v : GoString) : ∀ l : List GoString, v ∈ l →
    (withoutL v l).2 = true ∧ l.Perm (v :: (withoutL v l).1)
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : x = v
    · subst hx; simp [withoutL]
    · have hv : v ∈ xs := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hx
        · exact h
      obtain ⟨h1, h2⟩ := withoutL_perm v xs hv
      simp only [withoutL, hx, ↓reduceIte]
      exact ⟨h1, (h2.cons x).trans (List.Perm.swap v x _)⟩

theorem tokVals_perm {M M' : GMap Nat (GoString × GoString)} {p : GoString × GoString}
    (h : (pendIns M).Perm (p :: pendIns M')) (k : GoString) :
    (tokVals M k).Perm ((if p.1 = k then [p.2] else []) ++ tokVals M' k) := by
  unfold tokVals
  have h2 := (h.filter (fun q : GoString × GoString => decide (q.1 = k))).map Prod.snd
  rw [List.filter_cons] at h2
  by_cases hk : p.1 = k
  · simp only [hk, decide_true, ↓reduceIte, List.map_cons] at h2 ⊢; exact h2
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; simpa using h2

theorem sp_l {a b c : List GoString} (h : a.Perm b) (hs : a.Subperm c) : b.Subperm c :=
  h.symm.subperm.trans hs

theorem sp_r {a b c : List GoString} (h : b.Perm c) (hs : a.Subperm b) : a.Subperm c :=
  hs.trans h.subperm

theorem subperm_snoc {a b : List GoString} (h : a.Subperm b) (v : GoString) :
    (a ++ [v]).Subperm (b ++ [v]) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l ++ [v], hp.append_right _, hs.append_right _⟩

theorem setR_at (s : LtSt) (k : GoString) (r : Reg) : setR s k r k = r := by simp [setR]
theorem setR_ne (s : LtSt) {k k' : GoString} (r : Reg) (h : k' ≠ k) : setR s k r k' = s k' := by
  simp [setR, h]
theorem setB_at (st : Base) (k v : GoString) : setB st k v k = v := by simp [setB]
theorem setB_ne (st : Base) {k k' : GoString} (v : GoString) (h : k' ≠ k) : setB st k v k' = st k' := by
  simp [setB, h]

/-- An output whose `Unknown` is set steps as the unknown output. -/
theorem ltStep_unk_eq (s : LtSt) (i : Input) (o : Output) (h : o.Unknown' = true) :
    ltStep s i o = ltStep s i unkOutput := by
  unfold ltStep regStep; simp [h, unkOutput]

/-- The unknown output of an input other than a Put keeps the state. -/
theorem ltStep_unk_id (s : LtSt) (i : Input) (h : i.Kind' ≠ W64 1) : ltStep s i unkOutput = some s := by
  unfold ltStep regStep
  by_cases h0 : i.Kind' = W64 0
  · rw [if_pos h0]; simp [unkOutput, setR_self]
  · rw [if_neg h0, if_neg h]; simp [setR_self]

/-- A base step of an input other than a Put keeps the base. -/
theorem baseStep_keep {st st' : Base} {i : Input} {o : Output} (h : i.Kind' ≠ W64 1)
    (hb : baseStep st i o st') : st' = st := by
  obtain ⟨-, hb⟩ := hb
  by_cases h0 : i.Kind' = W64 0
  · rw [if_pos h0] at hb; exact hb.1
  · rw [if_neg h0, if_neg (fun h' => h h'.1)] at hb; exact hb

theorem outputBytes_unk : (outputBytes unkOutput).length < 2 ^ 63 := by
  simp [outputBytes, unkOutput, encBool, encU64_length, encStr]

/-- The unknown output with the base unchanged is a base step. -/
theorem baseStep_unk (st : Base) (i : Input) : baseStep st i unkOutput st := by
  refine ⟨outputBytes_unk, ?_⟩
  split
  · exact ⟨rfl, Or.inl rfl⟩
  · split
    · next h => exact absurd h.2 (by simp [unkOutput])
    · rfl

/-- Two outputs whose encodings fit a slice and agree are equal. -/
theorem out_inj {o o' : Output} (h : outEnc o = outEnc o') (ho' : (outputBytes o').length < 2 ^ 63) :
    o = o' :=
  outEnc_dec (h.trans (outEnc_eq o' ho'))

variable {s : LtSt} {st : Base} {M : GMap Nat (GoString × GoString)} {nx : Nat}

/-- **A read** of the base's value: a step of the model, R1 kept. -/
theorem ok_read (H : LtOk s st M nx) (i : Input) (hk0 : i.Kind' = W64 0) (y : Output)
    (hy : y.Unknown' = false) (hv : y.Val' = st i.Key') :
    ∃ s', ltStep s i y = some s' ∧ LtOk s' st M nx := by
  by_cases hc : st i.Key' = (s i.Key').cur
  · refine ⟨s, ?_, H⟩
    unfold ltStep regStep
    simp [hk0, hv, hc, setR_self]
  · have hsub := H.sub i.Key'
    simp only [extraV, hc, ↓reduceIte] at hsub
    have hm : st i.Key' ∈ (s i.Key').pend := hsub.subset (by simp)
    obtain ⟨h1, h2⟩ := withoutL_perm _ _ hm
    refine ⟨setR s i.Key' ⟨st i.Key', (withoutL (st i.Key') (s i.Key').pend).1⟩, ?_, ⟨H.fresh, ?_⟩⟩
    · unfold ltStep regStep
      simp [hk0, hy, hv, hc, h1]
    · intro k
      by_cases hk : k = i.Key'
      · subst hk
        simp only [extraV, setR_at, ↓reduceIte, List.append_nil]
        have h3 : (st i.Key' :: tokVals M i.Key').Subperm
            (st i.Key' :: (withoutL (st i.Key') (s i.Key').pend).1) :=
          sp_r h2 (sp_l (List.perm_append_singleton _ _) hsub)
        exact (List.subperm_cons _).1 h3
      · have := H.sub k
        simp only [extraV, setR_ne s _ hk] at this ⊢
        exact this

/-- **A known write's commit**, with the node's output: a step of the model, R1 kept at the base after. -/
theorem ok_known_write (H : LtOk s st M nx) (i : Input) (hk0 : i.Kind' ≠ W64 0) (y : Output)
    (hy : y.Unknown' = false) (st' : Base) (hb : baseStep st i y st') :
    ∃ s', ltStep s i y = some s' ∧ LtOk s' st' M nx := by
  obtain ⟨-, hb⟩ := hb
  rw [if_neg hk0] at hb
  by_cases hp : i.Kind' = W64 1 ∧ y.Ev' = W64 4
  · rw [if_pos hp] at hb
    subst hb
    refine ⟨setR s i.Key' { s i.Key' with cur := i.Val' }, ?_, ⟨H.fresh, ?_⟩⟩
    · unfold ltStep regStep; simp [hk0, hp.1, hp.2, hy]
    · intro k
      by_cases hk : k = i.Key'
      · subst hk
        simp only [extraV, setR_at, setB_at, ↓reduceIte, List.append_nil]
        exact (List.sublist_append_left _ _).subperm.trans (H.sub i.Key')
      · have := H.sub k
        simp only [extraV, setR_ne s _ hk, setB_ne st _ hk] at this ⊢
        exact this
  · rw [if_neg hp] at hb
    subst hb
    refine ⟨s, ?_, H⟩
    unfold ltStep regStep
    by_cases h1 : i.Kind' = W64 1
    · have h4 : y.Ev' ≠ W64 4 := fun h => hp ⟨h1, h⟩
      rw [if_neg hk0, if_pos h1, if_neg (by rw [hy]; decide), if_neg h4]; simp [setR_self]
    · rw [if_neg hk0, if_neg h1]; simp [setR_self]

/-- The base after a write's step, at another key. -/
theorem baseStep_ne {st' : Base} {i : Input} {y : Output} (hk0 : i.Kind' ≠ W64 0)
    (hb : baseStep st i y st') {k : GoString} (hk : k ≠ i.Key') : st' k = st k := by
  obtain ⟨-, hb⟩ := hb
  rw [if_neg hk0] at hb
  split at hb
  · rw [hb, setB_ne st _ hk]
  · rw [hb]

/-- **A write committed as unknown at its firing**: the unknown output's step, R1 kept at the base after. -/
theorem ok_unk_fire (H : LtOk s st M nx) (i : Input) (hk0 : i.Kind' ≠ W64 0) (y : Output) (st' : Base)
    (hb : baseStep st i y st') : ∃ s', ltStep s i unkOutput = some s' ∧ LtOk s' st' M nx := by
  by_cases h1 : i.Kind' = W64 1
  · refine ⟨setR s i.Key' { s i.Key' with pend := (s i.Key').pend ++ [i.Val'] }, ?_, ⟨H.fresh, ?_⟩⟩
    · unfold ltStep regStep; simp [hk0, h1, unkOutput]
    intro k
    by_cases hk : k = i.Key'
    · subst hk
      have hs := H.sub i.Key'
      have ht : (tokVals M i.Key').Subperm (s i.Key').pend :=
        (List.sublist_append_left _ _).subperm.trans hs
      obtain ⟨-, hb⟩ := hb
      rw [if_neg hk0] at hb
      split at hb
      · subst hb
        simp only [extraV, setR_at, setB_at]
        split
        · simpa using ht.trans (List.sublist_append_left _ _).subperm
        · exact subperm_snoc ht _
      · subst hb
        simp only [extraV, setR_at] at hs ⊢
        exact hs.trans (List.sublist_append_left _ _).subperm
    · have := H.sub k
      simp only [extraV, setR_ne s _ hk, baseStep_ne hk0 hb hk] at this ⊢
      exact this
  · refine ⟨s, ltStep_unk_id s i h1, ?_⟩
    rw [baseStep_keep h1 hb]; exact H

/-- **A Put committed as unknown with no answer**: pending, its token minted. -/
theorem ok_unk_mint (H : LtOk s st M nx) (i : Input) (hk1 : i.Kind' = W64 1) :
    ∃ s', ltStep s i unkOutput = some s' ∧
      LtOk s' st (GMap.insert nx (i.Key', i.Val') M) (nx + 1) := by
  have hk0 : i.Kind' ≠ W64 0 := by rw [hk1]; decide
  refine ⟨setR s i.Key' { s i.Key' with pend := (s i.Key').pend ++ [i.Val'] }, ?_, ⟨?_, ?_⟩⟩
  · unfold ltStep regStep; simp [hk0, hk1, unkOutput]
  · intro n hn
    show (GMap.insert nx (i.Key', i.Val') M) !! n = none
    rw [GMap.lookup_insert_ne _ _ (by omega)]
    exact H.fresh n (by omega)
  · intro k
    have hp := tokVals_perm (pendIns_insert M nx (i.Key', i.Val') (H.fresh nx (Nat.le_refl _))) k
    by_cases hk : k = i.Key'
    · subst hk
      simp only [↓reduceIte, List.singleton_append] at hp
      have hs := subperm_snoc (H.sub i.Key') i.Val'
      simp only [extraV, setR_at] at hs ⊢
      have hq : (tokVals (GMap.insert nx (i.Key', i.Val') M) i.Key' ++
          (if st i.Key' = (s i.Key').cur then [] else [st i.Key'])).Perm
          ((tokVals M i.Key' ++ (if st i.Key' = (s i.Key').cur then [] else [st i.Key'])) ++ [i.Val']) :=
        (hp.append_right _).trans (List.perm_append_singleton _ _).symm
      exact sp_l hq.symm hs
    · have hne : ¬ i.Key' = k := fun h => hk h.symm
      simp only [hne, ↓reduceIte, List.nil_append] at hp
      have := H.sub k
      simp only [extraV, setR_ne s _ hk] at this ⊢
      exact sp_l (hp.append_right _).symm this

/-- **A pending Put's update fires**: its token goes, R1 kept at the base after. -/
theorem ok_tok_fire (H : LtOk s st M nx) (n : Nat) (i : Input) (hk1 : i.Kind' = W64 1)
    (hn : M !! n = some (i.Key', i.Val')) (y : Output) (st' : Base) (hb : baseStep st i y st') :
    LtOk s st' (GMap.delete n M) nx := by
  have hk0 : i.Kind' ≠ W64 0 := by rw [hk1]; decide
  refine ⟨fun m hm => ?_, fun k => ?_⟩
  · show (GMap.delete n M) !! m = none
    by_cases e : n = m
    · subst e; exact GMap.lookup_delete _ _
    · rw [GMap.lookup_delete_ne _ e]; exact H.fresh m hm
  have hp := tokVals_perm (pendIns_delete M n _ hn) k
  by_cases hk : k = i.Key'
  · subst hk
    simp only [↓reduceIte, List.singleton_append] at hp
    have hs := sp_l (hp.append_right _) (H.sub i.Key')
    have ht : (i.Val' :: tokVals (GMap.delete n M) i.Key').Subperm (s i.Key').pend :=
      (List.sublist_append_left _ _).subperm.trans hs
    obtain ⟨-, hb⟩ := hb
    rw [if_neg hk0] at hb
    split at hb
    · subst hb
      simp only [extraV, setB_at]
      split
      · rw [List.append_nil]; exact (List.sublist_cons_self _ _).subperm.trans ht
      · exact sp_l (List.perm_append_singleton _ _).symm ht
    · subst hb
      exact (List.sublist_cons_self _ _).subperm.trans hs
  · have hne : ¬ i.Key' = k := fun h => hk h.symm
    simp only [hne, ↓reduceIte, List.nil_append] at hp
    have := H.sub k
    simp only [extraV, baseStep_ne hk0 hb hk] at this ⊢
    exact sp_l (hp.append_right _) this

end pure

/-- The model's step on boxed operations is `ltStep` (`ltM_step_box`, which needs the package's assumptions: the
ghost lemmas below take it as a hypothesis). -/
def ltBoxStep [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] : Prop :=
  ∀ (s : LtSt) (i : Input) (y : Output), ltM.step s (boxIn i, boxOut y) = ltStep s i y

/-! ## Ghost state, the invariant, the slot update -/

/-- The invariant's ghost names: lintest's model history, the base's history, the pending tokens. -/
structure LtNames where
  s : GName
  b : GName
  p : GName

def ltN : Namespace := nroot.@"ltPend"
/-- The invariant's namespace and the commit invariants' (`lt_choice`), both in `ltN`. -/
def ltCtxN : Namespace := ltN.@"ctx"
def ltReadN : Namespace := ltN.@"read"

theorem ltCtxN_sub (E : CoPset) (h : (↑ltN : CoPset) ⊆ E) : (↑ltCtxN : CoPset) ⊆ E :=
  fun p hp => h p (nclose_subseteq ltN "ctx" p hp)

theorem ltReadN_sub (E : CoPset) (h : (↑ltN : CoPset) ⊆ E) : (↑ltReadN : CoPset) ⊆ E \ ↑ltCtxN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  exact ⟨h p (nclose_subseteq ltN "read" p hp), fun h' =>
    (mask_ndot_ne' ltN "read" "ctx" (by decide) p hp |> (Std.LawfulSet.mem_diff).1).2 h'⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **lintest's library state** (see the file header). -/
def ltLib (γ : LtNames) (s : LtSt) : IProp GF :=
  iprop(∃ h : List (Input × Output), ghostVar γ.s (1 : Qp).half h ∗ ⌜ltRun h = some s⌝)

/-- **Half of the base** (see the file header). -/
def ltBase (γ : LtNames) (st : Base) : IProp GF :=
  iprop(∃ w : List (GoString × GoString), ghostVar γ.b (1 : Qp).half w ∗ ⌜baseOf w = st⌝)

/-- **A pending Put's token** (exclusive): the Put of `p.2` to `p.1`, committed as unknown under `n`. -/
def ltPendTok (γ : LtNames) (n : Nat) (p : GoString × GoString) : IProp GF :=
  ghostMapElem γ.p n (DFrac.own 1) p

/-- The invariant's contents (see the file header). -/
def ltBody (γ : LtNames) : IProp GF :=
  iprop(∃ (h : List (Input × Output)) (s : LtSt) (st : Base) (M : GMap Nat (GoString × GoString)) (nx : Nat),
    ghostVar γ.s (1 : Qp).half h ∗ ltBase γ st ∗ ghostMapAuth γ.p 1 M ∗ ⌜ltRun h = some s ∧ LtOk s st M nx⌝)

/-- **The pending-writes invariant** (persistent). -/
def ltCtx (γ : LtNames) : IProp GF := inv ltCtxN (ltBody γ)

instance ltCtx_persistent (γ : LtNames) : Persistent (ltCtx (GF := GF) γ) := by unfold ltCtx; infer_instance

instance ltBody_timeless (γ : LtNames) : Timeless (ltBody (GF := GF) γ) := by unfold ltBody ltBase; infer_instance

/-- The node's linearization point, one-shot (it cannot abort). -/
def ltLinF (γ : LtNames) (Eop : CoPset) (i : Input) (Φ : Output → IProp GF) : IProp GF :=
  iprop(|={⊤ \ Eop, ∅}=> ∃ st, ltBase γ st ∗
    ∀ (o : Output) (st' : Base), (⌜baseStep st i o st'⌝ ∗ ltBase γ st') ={∅, ⊤ \ Eop}=∗ Φ o)

/-- **The node's linearization point of `i`** (see the file header). -/
def ltLin (γ : LtNames) (Eop : CoPset) (i : Input) (Φ : Output → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (st : Base), ltBase γ st }> @ ⊤ \ Eop, ∅
    <{ ∀∀ (o : Output) (st' : Base), ⌜baseStep st i o st'⌝ ∗ ltBase γ st', COMM Φ o }>)

/-- **The slot update of the nodes' service** (see the file header): `Node.specSvc`'s `upd` is `fun _ => ltUpd γ Eop`. -/
def ltUpd (γ : LtNames) (Eop : CoPset) (i : Input) (Φ : Output → IProp GF) : IProp GF :=
  iprop(⌜ltInOk i⌝ ∗ if ltIsWrite i then ltLin γ Eop i Φ else iprop(□ ltLin γ Eop i Φ))

/-- lintest's update for `boxIn i` (the `▷` stripped): `ltDo.law`'s, with the continuation `K` of the committed
output. -/
def ltAU (γ : LtNames) (Eapp : CoPset) (ks : List GoString) (i : Input) (K : GoInterface → IProp GF) :
    IProp GF :=
  iprop(|={⊤ \ Eapp, ∅}=> ∃ s, ltLib γ s ∗ ∀ s' (o : GoInterface),
    (ltLib γ s' ∗ ⌜ltM.step s (boxIn i, o) = some s'⌝) -∗ |={∅, ⊤ \ Eapp}=> K o)

/-- **The invariant at the start**: the model's initial state, the base empty, nothing pending; the base's other
half (the nodes'). -/
theorem lt_alloc (E : CoPset) :
    ⊢ |={E}=> ∃ γ, ltCtx (GF := GF) γ ∗ ltLib γ ltInit ∗ ltBase γ (baseOf []) := by
  imod ghostVar_alloc (GF := GF) ([] : List (Input × Output)) with ⟨%γs, Hv⟩
  icases (ghostVar_split_half γs 1 ([] : List (Input × Output))).mp $$ Hv with ⟨Hv1, Hv2⟩
  imod ghostVar_alloc (GF := GF) ([] : List (GoString × GoString)) with ⟨%γb, Hb⟩
  icases (ghostVar_split_half γb 1 ([] : List (GoString × GoString))).mp $$ Hb with ⟨Hb1, Hb2⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := GoString × GoString) with ⟨%γp, Hm⟩
  imod inv_alloc ltCtxN E (ltBody (Gg := Gg) ⟨γs, γb, γp⟩) $$ [Hv1 Hb1 Hm] with #Hinv
  · inext
    unfold ltBody ltBase
    iexists [], ltInit, baseOf [], ∅, 0
    iframe Hv1 Hm
    isplitl [Hb1]
    · iexists []
      iframe Hb1
      ipureintro; rfl
    ipureintro; exact ⟨rfl, ltOk_init⟩
  imodintro
  iexists ⟨γs, γb, γp⟩
  unfold ltCtx ltLib ltBase
  iframe Hinv
  isplitl [Hv2]
  · iexists []
    iframe Hv2
    ipureintro; rfl
  · iexists []
    iframe Hb2
    ipureintro; rfl

/-- **A persistent one-shot update is an update**: its abort fires it with the unknown output, the base unchanged,
dropping what the firing gives. -/
theorem ltLinF_lin (γ : LtNames) (Eop : CoPset) (i : Input) (Φ : Output → IProp GF) :
    □ ltLinF γ Eop i Φ ⊢ ltLin γ Eop i Φ := by
  unfold ltLin
  iintro #H
  iauintro
  unfold atomic_acc
  unfold ltLinF
  imod H with ⟨%st, Hs, Hc⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists st
  iframe Hs
  isplit
  · iintro Hs
    imod Hc $$ %unkOutput %st [Hs] with -
    · isplitr
      · ipureintro; exact baseStep_unk st i
      · iexact Hs
    imodintro
    itrivial
  · iintro %o %st' ⟨%hb, Hs⟩
    iapply Hc $$ %o %st'
    isplitr
    · ipureintro; exact hb
    · iexact Hs

/-- **The update with no result of an input other than a Put**, persistently: it keeps the base. -/
theorem ltNoop {Eop : CoPset} (hE : (↑ltN : CoPset) ⊆ ⊤ \ Eop) (γ : LtNames) (i : Input)
    (hk1 : i.Kind' ≠ W64 1) :
    ltCtx (GF := GF) γ ⊢ □ ltLin γ Eop i (fun _ => iprop(True)) := by
  iintro #Hinv
  imodintro
  iapply ltLinF_lin
  imodintro
  unfold ltLinF ltCtx
  have hc := ltCtxN_sub _ hE
  iinv Hinv with >Hi Hclose
  iunfold ltBody at Hi
  icases Hi with ⟨%h, %s, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose2
  iexists st
  iframe Hs
  iintro %o %st' ⟨%hb, Hs⟩
  imod Hclose2 with -
  imod Hclose $$ [Hv Hs Hm] with -
  · inext
    unfold ltBody
    iexists h, s, st', M, nx
    iframe Hv Hs Hm
    ipureintro
    rw [baseStep_keep hk1 hb]
    exact Hok
  imodintro
  itrivial

/-- **A pending Put's update with no result**: it fires once (its token). -/
theorem ltTokFire {Eop : CoPset} (hE : (↑ltN : CoPset) ⊆ ⊤ \ Eop) (γ : LtNames) (n : Nat) (i : Input)
    (hk1 : i.Kind' = W64 1) :
    ⊢ ltCtx (GF := GF) γ -∗ ltPendTok γ n (i.Key', i.Val') -∗ ltLin γ Eop i (fun _ => iprop(True)) := by
  iintro #Hinv Htok
  unfold ltLin
  iauintro
  unfold atomic_acc ltCtx
  have hc := ltCtxN_sub _ hE
  iinv Hinv with >Hi Hclose
  iunfold ltBody at Hi
  icases Hi with ⟨%h, %s, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
  unfold ltPendTok
  icases ghost_map_lookup $$ Hm Htok with %hn
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists st
  iframe Hs
  isplit
  · iintro Hs
    imod Hclose2 with -
    imod Hclose $$ [Hv Hs Hm] with -
    · inext
      unfold ltBody
      iexists h, s, st, M, nx
      iframe Hv Hs Hm
      ipureintro; exact Hok
    imodintro
    iexact Htok
  iintro %o %st' ⟨%hb, Hs⟩
  imod Hclose2 with -
  imod ghost_map_delete $$ Hm Htok with Hm
  imod Hclose $$ [Hv Hs Hm] with -
  · inext
    unfold ltBody
    iexists h, s, st', GMap.delete n M, nx
    iframe Hv Hs Hm
    ipureintro; exact ⟨Hok.1, ok_tok_fire Hok.2 n i hk1 hn o st' hb⟩
  imodintro
  itrivial

/-- **lintest's update committed** at the model step `(i, y)` from the invariant's history `h`. -/
theorem lt_commit (hbox : ltBoxStep) (γ : LtNames) (Eapp E : CoPset) (hsub : ⊤ \ Eapp ⊆ E) (ks : List GoString) (i : Input)
    (K : GoInterface → IProp GF) (h : List (Input × Output)) (s : LtSt) (hr : ltRun h = some s)
    (y : Output) (s' : LtSt) (hs : ltStep s i y = some s') :
    ⊢ ltAU γ Eapp ks i K -∗ ghostVar γ.s (1 : Qp).half h -∗
      |={E, ∅}=> ghostVar γ.s (1 : Qp).half (h ++ [(i, y)]) ∗ |={∅, E}=> K (boxOut y) := by
  have Hr' : ltRun (h ++ [(i, y)]) = some s' := by rw [ltRun_snoc, hr]; exact hs
  iintro HU Hv
  imod (fupd_mask_subseteq hsub) with Hclose3
  unfold ltAU
  imod HU with ⟨%s0, Hl, HU⟩
  unfold ltLib
  icases Hl with ⟨%h0, Hl, %Hr0⟩
  ihave %Heq := ghostVar_agree γ.s h (1 : Qp).half h0 (1 : Qp).half $$ Hv Hl
  subst Heq
  have Hs0 : s0 = s := Option.some.inj (Hr0.symm.trans hr)
  subst Hs0
  imod ghostVar_update_halves (h ++ [(i, y)]) γ.s h h $$ Hv Hl with ⟨Hv, Hl⟩
  imodintro
  iframe Hv
  imod HU $$ %s' %(boxOut y) [Hl] with HK
  · isplitl [Hl]
    · iexists _
      iframe Hl
      ipureintro; exact Hr'
    · ipureintro
      rw [hbox]; exact hs
  imod Hclose3 with -
  imodintro
  iexact HK

/-- **The orchestrator's choice** for `Do` (see the file header). -/
theorem lt_choice {Eop : CoPset} (hbox : ltBoxStep) (hE : (↑ltN : CoPset) ⊆ ⊤ \ Eop) (γ : LtNames) (ks : List GoString)
    (i : Input) (hkey : ltInOk i) (K : GoInterface → IProp GF) :
    ⊢ ltCtx (GF := GF) γ -∗ ▷ ltAU γ (Eop ∪ ↑ltN) ks i K -∗
      ∀ (known : Bool) (bs : List w8), £ 1 -∗ |={⊤}=> if known then
        (∃ Φb : Output → IProp GF, ltUpd γ Eop i Φb ∗
          (∀ o, ⌜outEnc o = bs ∧ o.Unknown' = false⌝ -∗ Φb o -∗ £ 1 ={⊤}=∗ K (boxOut o)))
        else (K (boxOut unkOutput) ∗ ltUpd γ Eop i (fun _ => iprop(True))) := by
  have hctx := ltCtxN_sub _ hE
  have hsub : ⊤ \ (Eop ∪ ↑ltN) ⊆ (⊤ \ Eop) \ ↑ltCtxN := by
    intro p hp
    rw [Std.LawfulSet.mem_diff] at hp ⊢
    rw [Std.LawfulSet.mem_union, not_or] at hp
    exact ⟨(Std.LawfulSet.mem_diff).2 ⟨hp.1, hp.2.1⟩,
      fun h => hp.2.2 (nclose_subseteq ltN "ctx" p h)⟩
  have hsub' : ⊤ \ (Eop ∪ ↑ltN) ⊆ ⊤ \ ↑ltCtxN := by
    intro p hp
    have := hsub p hp
    rw [Std.LawfulSet.mem_diff] at this ⊢
    exact ⟨CoPset.mem_full, this.2⟩
  have hsubR : ⊤ \ (Eop ∪ ↑ltN) ⊆ ((⊤ \ Eop) \ ↑ltCtxN) \ ↑ltReadN := by
    intro p hp
    have h1 := hsub p hp
    rw [Std.LawfulSet.mem_diff] at hp ⊢
    rw [Std.LawfulSet.mem_union, not_or] at hp
    exact ⟨h1, fun h => hp.2.2 (nclose_subseteq ltN "read" p h)⟩
  have hreadN : (↑ltReadN : CoPset) ⊆ (⊤ \ Eop) \ ↑ltCtxN := ltReadN_sub _ hE
  have hreadT : (↑ltReadN : CoPset) ⊆ ⊤ := fun p _ => CoPset.mem_full
  iintro #Hinv HU %known %bs Hlc
  cases known with
  | true =>
    simp only [↓reduceIte]
    cases hw : ltIsWrite i with
    | true =>
      have hk0 : i.Kind' ≠ W64 0 := by simpa [ltIsWrite] using hw
      imod dghostVar_alloc (GF := GF) (none : Option Output) with ⟨%γc, Hγc⟩
      imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
      imod token_alloc (GF := GF) with ⟨%γf, Hf⟩
      imod inv_alloc ltReadN ⊤ (iprop(
          (ltAU γ (Eop ∪ ↑ltN) ks i K ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option Output)) ∨
          (token γf ∗ dghostVar γc (DFrac.own 1) (none : Option Output)) ∨
          (∃ o : Output, ⌜outEnc o = bs ∧ (outputBytes o).length < 2 ^ 63⌝ ∗
            dghostVar γc DFrac.discard (some o) ∗ token γf ∗ (K (boxOut o) ∨ token γt)))) $$ [HU Hlc Hγc]
        with #Hci
      · iintro !>
        ileft
        iframe HU Hlc Hγc
      imodintro
      iexists (fun o => iprop(⌜outEnc o = bs ∧ o.Unknown' = false⌝ → dghostVar γc DFrac.discard (some o)))
      isplitl [Hf]
      · unfold ltUpd
        rw [if_pos hw]
        isplitr
        · ipureintro; exact hkey
        unfold ltLin
        iauintro
        unfold atomic_acc ltCtx
        iinv Hinv with >Hi Hclose
        try (exact hctx)
        iunfold ltBody at Hi
        icases Hi with ⟨%h, %s0, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
        iinv Hci with Hc Hclosec
        try (exact hreadN)
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hclose2
        isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
        iexists st
        iframe Hs
        isplit
        · -- abort: nothing moved
          iintro Hs
          imod Hclose2 with -
          imod Hclosec $$ [Hc] with -
          · inext; iexact Hc
          imod Hclose $$ [Hv Hs Hm] with -
          · inext
            unfold ltBody
            iexists h, s0, st, M, nx
            iframe Hv Hs Hm
            ipureintro; exact Hok
          imodintro
          iexact Hf
        iintro %o %st' ⟨%hb, Hs⟩
        imod Hclose2 with -
        icases Hc with (⟨HU, >Hlc, >Hγc⟩ | ⟨>Hf', -⟩ | Hc)
        · imod (lc_fupd_elim_later (PROP := IProp GF) (E := ((⊤ \ Eop) \ ↑ltCtxN) \ ↑ltReadN)
            (P := ltAU γ (Eop ∪ ↑ltN) ks i K)) $$ Hlc HU with HU
          by_cases hm : outEnc o = bs ∧ o.Unknown' = false
          · obtain ⟨s', hs', Hok'⟩ := ok_known_write Hok.2 i hk0 o hm.2 st' hb
            have Hr' : ltRun (h ++ [(i, o)]) = some s' := by rw [ltRun_snoc, Hok.1]; exact hs'
            imod lt_commit hbox γ (Eop ∪ ↑ltN) _ hsubR ks i K h s0 Hok.1 o s' hs' $$ HU Hv with ⟨Hv, HK⟩
            imod HK with HK
            imod dghostVar_update (some o) γc none $$ Hγc with Hγc
            imod dghostVar_persist γc 1 (some o) $$ Hγc with #Hγc
            imod Hclosec $$ [HK Hf] with -
            · inext
              iright
              iright
              iexists o
              iframe Hγc Hf
              isplit
              · ipureintro; exact ⟨hm.1, hb.1⟩
              ileft; iexact HK
            imod Hclose $$ [Hv Hs Hm] with -
            · inext
              unfold ltBody
              iexists h ++ [(i, o)], s', st', M, nx
              iframe Hv Hs Hm
              ipureintro; exact ⟨Hr', Hok'⟩
            imodintro
            iintro %-
            iexact Hγc
          · obtain ⟨s', hs', Hok'⟩ := ok_unk_fire Hok.2 i hk0 o st' hb
            have Hr' : ltRun (h ++ [(i, unkOutput)]) = some s' := by rw [ltRun_snoc, Hok.1]; exact hs'
            imod lt_commit hbox γ (Eop ∪ ↑ltN) _ hsubR ks i K h s0 Hok.1 unkOutput s' hs' $$ HU Hv
              with ⟨Hv, HK⟩
            imod HK with -
            imod Hclosec $$ [Hf Hγc] with -
            · inext
              iright
              ileft
              iframe Hf Hγc
            imod Hclose $$ [Hv Hs Hm] with -
            · inext
              unfold ltBody
              iexists h ++ [(i, unkOutput)], s', st', M, nx
              iframe Hv Hs Hm
              ipureintro; exact ⟨Hr', Hok'⟩
            imodintro
            iintro %hm'
            exact absurd hm' hm
        · iexfalso
          iapply token_exclusive γf $$ Hf Hf'
        · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
          icases Hc with ⟨-, -, >Hf', -⟩
          iexfalso
          iapply token_exclusive γf $$ Hf Hf'
      · -- `Do`'s return: the answer's bytes are `bs`, so it is the committed output
        iintro %o %hbo HΦ Hlc
        ihave #Hγo := HΦ $$ %hbo
        iinv Hci with Hc Hclosec
        try (exact hreadT)
        icases Hc with (⟨-, -, >Hγc⟩ | ⟨-, >Hγc⟩ | Hc)
        · icases dghostVar_agree γc (none : Option Output) (DFrac.own 1) (some o) DFrac.discard
            $$ Hγc Hγo with %h
          cases h
        · icases dghostVar_agree γc (none : Option Output) (DFrac.own 1) (some o) DFrac.discard
            $$ Hγc Hγo with %h
          cases h
        · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
          icases Hc with ⟨>%hbo', >#Hγo', >Hf', HK⟩
          icases dghostVar_agree γc (some o') DFrac.discard (some o) DFrac.discard
            $$ Hγo' Hγo with %h
          cases h
          icases HK with (HK | >Htok')
          · imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤ \ ↑ltReadN) (P := K (boxOut o))) $$ Hlc HK
              with HK
            imod Hclosec $$ [Htok Hf'] with -
            · inext
              iright
              iright
              iexists o
              iframe Hγo' Hf'
              isplit
              · ipureintro; exact hbo'
              iright; iexact Htok
            imodintro
            iexact HK
          · iexfalso
            iapply token_exclusive γt $$ Htok Htok'
    | false =>
      have hk0 : i.Kind' = W64 0 := by simpa [ltIsWrite] using hw
      imod dghostVar_alloc (GF := GF) (none : Option Output) with ⟨%γc, Hγc⟩
      imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
      imod inv_alloc ltReadN ⊤ (iprop(
          (ltAU γ (Eop ∪ ↑ltN) ks i K ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option Output)) ∨
          (∃ o : Output, ⌜outEnc o = bs ∧ (outputBytes o).length < 2 ^ 63⌝ ∗
            dghostVar γc DFrac.discard (some o) ∗ (K (boxOut o) ∨ token γt)))) $$ [HU Hlc Hγc]
        with #Hci
      · iintro !>
        ileft
        iframe HU Hlc Hγc
      imodintro
      iexists (fun o => iprop(⌜outEnc o = bs ∧ o.Unknown' = false⌝ → dghostVar γc DFrac.discard (some o)))
      isplitr [Htok]
      · unfold ltUpd
        rw [if_neg (by rw [hw]; decide)]
        isplitr
        · ipureintro; exact hkey
        imodintro
        iapply ltLinF_lin
        imodintro
        unfold ltLinF ltCtx
        iinv Hinv with >Hi Hclose
        try (exact hctx)
        iunfold ltBody at Hi
        icases Hi with ⟨%h, %s0, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
        iinv Hci with Hc Hclosec
        try (exact hreadN)
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hclose2
        iexists st
        iframe Hs
        iintro %o %st' ⟨%hb, Hs⟩
        imod Hclose2 with -
        have hst : st' = st := baseStep_keep (by rw [hk0]; decide) hb
        subst hst
        by_cases hm : outEnc o = bs ∧ o.Unknown' = false
        · have hv : o.Val' = st' i.Key' := by
            obtain ⟨-, hb2⟩ := hb
            rw [if_pos hk0] at hb2
            rcases hb2.2 with h' | h'
            · rw [hm.2] at h'; cases h'
            · exact h'
          icases Hc with (⟨HU, >Hlc, >Hγc⟩ | Hc)
          · -- the first firing with the answer's bytes: commit here
            imod (lc_fupd_elim_later (PROP := IProp GF) (E := ((⊤ \ Eop) \ ↑ltCtxN) \ ↑ltReadN)
              (P := ltAU γ (Eop ∪ ↑ltN) ks i K)) $$ Hlc HU with HU
            obtain ⟨s', hs', Hok'⟩ := ok_read Hok.2 i hk0 o hm.2 hv
            have Hr' : ltRun (h ++ [(i, o)]) = some s' := by rw [ltRun_snoc, Hok.1]; exact hs'
            imod lt_commit hbox γ (Eop ∪ ↑ltN) _ hsubR ks i K h s0 Hok.1 o s' hs' $$ HU Hv with ⟨Hv, HK⟩
            imod HK with HK
            imod dghostVar_update (some o) γc none $$ Hγc with Hγc
            imod dghostVar_persist γc 1 (some o) $$ Hγc with #Hγc
            imod Hclosec $$ [HK] with -
            · inext
              iright
              iexists o
              iframe Hγc
              isplit
              · ipureintro; exact ⟨hm.1, hb.1⟩
              ileft; iexact HK
            imod Hclose $$ [Hv Hs Hm] with -
            · inext
              unfold ltBody
              iexists h ++ [(i, o)], s', st', M, nx
              iframe Hv Hs Hm
              ipureintro; exact ⟨Hr', Hok'⟩
            imodintro
            iintro %-
            iexact Hγc
          · -- committed before, with the same bytes: the same output
            imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
            icases Hc with ⟨>%hbo', >#Hγo, HK⟩
            have heq : o' = o := out_inj (hbo'.1.trans hm.1.symm) hb.1
            subst heq
            imod Hclosec $$ [HK] with -
            · inext
              iright
              iexists o'
              iframe Hγo HK
              ipureintro; exact hbo'
            imod Hclose $$ [Hv Hs Hm] with -
            · inext
              unfold ltBody
              iexists h, s0, st', M, nx
              iframe Hv Hs Hm
              ipureintro; exact Hok
            imodintro
            iintro %-
            iexact Hγo
        · -- another output: nothing to commit
          imod Hclosec $$ [Hc] with -
          · inext; iexact Hc
          imod Hclose $$ [Hv Hs Hm] with -
          · inext
            unfold ltBody
            iexists h, s0, st', M, nx
            iframe Hv Hs Hm
            ipureintro; exact Hok
          imodintro
          iintro %hm'
          exact absurd hm' hm
      · -- `Do`'s return: the answer's bytes are `bs`, so it is the committed output
        iintro %o %hbo HΦ Hlc
        ihave #Hγo := HΦ $$ %hbo
        iinv Hci with Hc Hclosec
        try (exact hreadT)
        icases Hc with (⟨-, -, >Hγc⟩ | Hc)
        · icases dghostVar_agree γc (none : Option Output) (DFrac.own 1) (some o) DFrac.discard
            $$ Hγc Hγo with %h
          cases h
        · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
          icases Hc with ⟨>%hbo', >#Hγo', HK⟩
          icases dghostVar_agree γc (some o') DFrac.discard (some o) DFrac.discard
            $$ Hγo' Hγo with %h
          cases h
          icases HK with (HK | >Htok')
          · imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤ \ ↑ltReadN) (P := K (boxOut o))) $$ Hlc HK
              with HK
            imod Hclosec $$ [Htok] with -
            · inext
              iright
              iexists o
              iframe Hγo'
              isplit
              · ipureintro; exact hbo'
              iright; iexact Htok
            imodintro
            iexact HK
          · iexfalso
            iapply token_exclusive γt $$ Htok Htok'
  | false =>
    -- no answer will come: commit now, with the unknown output
    simp only [Bool.false_eq_true, ↓reduceIte]
    imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤)
      (P := ltAU γ (Eop ∪ ↑ltN) ks i K)) $$ Hlc HU with HU
    have htop : (↑ltCtxN : CoPset) ⊆ ⊤ := fun p _ => CoPset.mem_full
    unfold ltCtx
    iinv Hinv with >Hi Hclose
    try (exact htop)
    iunfold ltBody at Hi
    icases Hi with ⟨%h, %s0, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
    by_cases hk1 : i.Kind' = W64 1
    · obtain ⟨s', hs', Hok'⟩ := ok_unk_mint Hok.2 i hk1
      have Hr' : ltRun (h ++ [(i, unkOutput)]) = some s' := by rw [ltRun_snoc, Hok.1]; exact hs'
      imod ghost_map_insert nx (i.Key', i.Val') (Hok.2.fresh nx (Nat.le_refl _)) $$ Hm with ⟨Hm, Htok⟩
      imod lt_commit hbox γ (Eop ∪ ↑ltN) _ hsub' ks i K h s0 Hok.1 unkOutput s' hs' $$ HU Hv with ⟨Hv, HK⟩
      imod HK with HK
      imod Hclose $$ [Hv Hs Hm] with -
      · inext
        unfold ltBody
        iexists h ++ [(i, unkOutput)], s', st, GMap.insert nx (i.Key', i.Val') M, nx + 1
        iframe Hv Hs Hm
        ipureintro; exact ⟨Hr', Hok'⟩
      imodintro
      iframe HK
      have hw : ltIsWrite i = true := by simp [ltIsWrite, hk1]
      unfold ltUpd
      rw [if_pos hw]
      isplitr
      · ipureintro; exact hkey
      iapply ltTokFire hE γ nx i hk1 $$ [] [Htok]
      · unfold ltCtx; iexact Hinv
      · unfold ltPendTok; iexact Htok
    · have hs' := ltStep_unk_id s0 i hk1
      have Hr' : ltRun (h ++ [(i, unkOutput)]) = some s0 := by rw [ltRun_snoc, Hok.1]; exact hs'
      imod lt_commit hbox γ (Eop ∪ ↑ltN) _ hsub' ks i K h s0 Hok.1 unkOutput s0 hs' $$ HU Hv with ⟨Hv, HK⟩
      imod HK with HK
      imod Hclose $$ [Hv Hs Hm] with -
      · inext
        unfold ltBody
        iexists h ++ [(i, unkOutput)], s0, st, M, nx
        iframe Hv Hs Hm
        ipureintro; exact ⟨Hr', Hok.2⟩
      imodintro
      iframe HK
      ihave #Hn := ltNoop hE γ i hk1 $$ [Hinv]
      · unfold ltCtx; iexact Hinv
      unfold ltUpd
      isplitr
      · ipureintro; exact hkey
      split
      · iexact Hn
      · imodintro; iexact Hn

end defs

/-! ## The law -/

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

include package_sem in
/-- **`ltDo.law`** at the nodes' slot update `ltUpd γ Eop` (see the file header), from `Do.spec_svc`: each call
carries the invariant and its node's `readTries` call units. -/
theorem ltDo_law (wp_Do : Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := Output))
    {Eop : CoPset} (hE : (↑ltN : CoPset) ⊆ ⊤ \ Eop) (γ : LtNames) (ks : List GoString)
    (inOk : w64 → GoInterface → IProp GF)
    (hin : ∀ c x, inOk c x ⊢ ⌜∃ i, x = boxIn i ∧ i.Key' ∈ ks ∧ i.Val'.length ≤ 256⌝)
    (hks : ∀ k ∈ ks, k ∈ ltRegKeys) (maxTTL : w64) :
    ltDo.law (ltUpd (Gg := hG.goose_globalGS) γ Eop) ks inOk (ltLib (Gg := hG.goose_globalGS) γ)
      (Eop ∪ ↑ltN)
      (fun a => iprop(ltCtx (Gg := hG.goose_globalGS) γ ∗ budUnits (Gg := hG.goose_globalGS) a readTries))
      maxTTL := by
  intro c a cd d x _
  iintro #Hpkg #Hmap #Hsvc #Hcd
  imodintro
  iintro %Φ' ⟨Hin, Htt, #Hctx, Hbud⟩ HAU
  ihave %Hx := hin c x $$ Hin
  obtain ⟨i, rfl, hk, hv⟩ := Hx
  ihave Hch := lt_choice (Gg := hG.goose_globalGS) (ltM_step_box (hlc := HasLC.hasLC) (GF := GF)) hE γ ks i ⟨hks _ hk, hv⟩
    (fun o => iprop(∀ o' : GoInterface,
      (⌜∀ s, (ltS (GF := GF) ks).M.step s (boxIn i, o') = (ltS (GF := GF) ks).M.step s (boxIn i, o)⌝ ∗
        (ltS (GF := GF) ks).ioOk (boxIn i) o' ∗ perclient.applyTok) -∗ Φ' #o'))
    $$ Hctx [HAU]
  · inext
    unfold ltAU
    simp only [ltS]
    iexact HAU
  wp_apply (wp_Do (ltSvc (ltUpd (Gg := hG.goose_globalGS) γ Eop)) a (boxIn i) i _ _ (fun _ => iprop(True))
    cd d) $$ [Hch Hbud] as %v Hv
  · iframe #
    iframe Hbud
    isplitr
    · simp only [ltSvc]; ipureintro; trivial
    isplitr
    · cases hw : ltIsWrite i
      · have hk1 : i.Kind' ≠ W64 1 := by
          have : i.Kind' = W64 0 := by simpa [ltIsWrite] using hw
          rw [this]; decide
        simp only [ltSvc, hw, Bool.false_eq_true, ↓reduceIte]
        ihave #Hn := ltNoop (Gg := hG.goose_globalGS) hE γ i hk1 $$ Hctx
        imodintro
        unfold ltUpd
        rw [if_neg (by rw [hw]; decide)]
        isplitr
        · ipureintro; exact ⟨hks _ hk, hv⟩
        imodintro
        iexact Hn
      · simp only [ltSvc, hw, ↓reduceIte]
        itrivial
    simp only [ltSvc]
    iexact Hch
  simp only [ltSvc] at *
  icases Hv with (⟨%o, %Hvo, %Hu, HK⟩ | ⟨HK, Hv⟩)
  · subst Hvo
    ihave Hio : (ltS (GF := GF) ks).ioOk (boxIn i) (boxOut o) $$ []
    · simp only [ltS]; ipureintro; exact ⟨i, o, rfl, rfl, hk⟩
    iapply HK
    iframe Hio Htt
    ipureintro
    intro s; rfl
  · ihave %Hv' : ⌜∃ o : Output, v = boxOut o ∧ o.Unknown' = true⌝ $$ [Hv]
    · icases Hv with (%Hu | %Hu | ⟨%o, %Hvo, %Hu, -⟩)
      · ipureintro; exact ⟨unkOutput, Hu, rfl⟩
      · ipureintro; exact ⟨unkOutput, Hu, rfl⟩
      · ipureintro; exact ⟨o, Hvo, Hu⟩
    obtain ⟨o, rfl, hu⟩ := Hv'
    ihave Hio : (ltS (GF := GF) ks).ioOk (boxIn i) (boxOut o) $$ []
    · simp only [ltS]; ipureintro; exact ⟨i, o, rfl, rfl, hk⟩
    iapply HK
    iframe Hio Htt
    ipureintro
    intro s
    simp only [ltS]; rw [ltM_step_box (hlc := HasLC.hasLC) (GF := GF), ltM_step_box (hlc := HasLC.hasLC) (GF := GF),
      ltStep_unk_eq s i o hu]

/-- `Gen`'s key is one of `ltKeys`. -/
theorem genIn_key {pfx : GoString} {nkeys caches maxTTL maxWait c : w64} {x : Input}
    (h : genIn pfx nkeys caches maxTTL maxWait c x) : x.Key' ∈ ltKeys pfx nkeys := by
  obtain ⟨-, ⟨i, h0, h1, hk⟩, -, -⟩ := h
  rw [hk]
  unfold ltKeys
  refine List.mem_map.2 ⟨(sint.Z i).toNat, List.mem_range.2 (by omega), ?_⟩
  have hw : W64 (((sint.Z i).toNat : Nat) : Int) = i := by
    rw [Int.toNat_of_nonneg h0]
    first | word | exact BitVec.ofInt_toInt | simp
  rw [hw]

/-- `Gen`'s inputs are boxed inputs over `ltKeys` (`ltDo_law`'s `hin`). -/
theorem genOk_key (pfx : GoString) (nkeys caches maxTTL maxWait c : w64) (v : GoInterface) :
    genOk (GF := GF) pfx nkeys caches maxTTL maxWait c v ⊢
      ⌜∃ i, v = boxIn i ∧ i.Key' ∈ ltKeys pfx nkeys ∧ i.Val'.length ≤ 256⌝ := by
  unfold genOk
  iintro %H
  ipureintro
  obtain ⟨x, hv, hg⟩ := H
  exact ⟨x, hv, genIn_key hg, hg.2.2.1⟩

/-- **A node's call units as `ltDo.law`'s per-call resource** (with the invariant). -/
theorem lt_calls (γ : LtNames) (a : GoString) : ∀ n : Nat,
    ltCtx (Gg := hG.goose_globalGS) γ ∗ budUnits (Gg := hG.goose_globalGS) a (n * readTries) ⊢
      EtcdGrove.perclient.calls
        (iprop(ltCtx (Gg := hG.goose_globalGS) γ ∗ budUnits (Gg := hG.goose_globalGS) a readTries)) n
  | 0 => by
    iintro -
    simp only [EtcdGrove.perclient.calls]
    itrivial
  | n + 1 => by
    rw [Nat.succ_mul, EtcdGrove.perclient.calls_succ]
    iintro ⟨#Hc, H⟩
    ihave ⟨Hn, Hm⟩ := budUnits_split (Gg := hG.goose_globalGS) a readTries (n * readTries) $$ H
    isplitl [Hm]
    · iframe Hc Hm
    · iapply (lt_calls γ a n)
      iframe Hc Hn

/-- `lt_calls` over the nodes. -/
theorem lt_calls_list (γ : LtNames) (ns : List GoString) (n : Nat) :
    ltCtx (Gg := hG.goose_globalGS) γ ∗ ([∗list] a ∈ ns, budUnits (Gg := hG.goose_globalGS) a (n * readTries)) ⊢
      [∗list] a ∈ ns, EtcdGrove.perclient.calls
        (iprop(ltCtx (Gg := hG.goose_globalGS) γ ∗ budUnits (Gg := hG.goose_globalGS) a readTries)) n := by
  iintro ⟨#Hc, H⟩
  iapply (BigSepL.bigSepL_impl (Ψ := fun _ a => EtcdGrove.perclient.calls
    (iprop(ltCtx (Gg := hG.goose_globalGS) γ ∗ budUnits (Gg := hG.goose_globalGS) a readTries)) n)) $$ H
  imodintro
  iintro %k %a %_ Ha
  iapply (lt_calls γ a n)
  iframe Hc Ha

end law

end leasetiming
end EtcdGrove
end Perennial
