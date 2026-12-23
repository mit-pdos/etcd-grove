/-
Lean-first (no Rocq counterpart).

# txnwork: `Apply`'s commits over the extended model (kvscw-tw19, #84, 2026-12-06)

What `Apply`'s proof (`Apply.lean`) takes at its linearization points, under lintest's commit-then-answer
`decApplySpec` (`Spec/.../txnwork/Apply.lean`): the state committed is always `reach c₁` for the real
configuration `c₁` after the operation (`Inv.lean`'s header), and the answer, chosen at return, steps the
committed-from state `reach c₀` to a superset of it (`tSeq_of_step`).

## The continuations

`linU γ i Φ` is the atomic triple's update (its `▷` stripped), `linK i Φ S S'` its continuation after a
commit from `S` to `S'`. At a commit `Apply` turns the latter into the one it needs at return:

- `contOk i m Φ st`: any answer `ym` the model allows `m` at the store `st` (`outOkAt`, what `call`'s spec
  gives at the state its update fired at) is accepted (`contOk_of`: the commit was from a state holding a
  configuration of store `st`, to the configurations `m` steps it to);
- `contErr i m Φ`: a failed call's answer (`contErr_of`).

## The commits

- `errW_commit`/`errR_commit`: a call whose prophecy says it fails commits at once, a write as pending
  (with the pending write's token `pendTok`), a read (`isWriteL` false) as nothing;
- `okNow_commit`: a transaction the handler's check refuses (`staticRef`), prophecy `ok`, commits at once;
- `write_ok_au`: a write whose prophecy says `ok` hands the server an update fired at most once
  (`kvOpAu1`) committing at its firing (`wQ`: the state good and `contOk` at it);
- `write_pend_au`: a pending write's update (its firing applies it); `noop_au`: the update of a failed
  operation the model does not write (a transaction with only reads, not read-only on the wire), whose
  firing changes nothing the model sees;
- `read_ok_au`: a read whose prophecies say `ok` at revision `R`: the persistent read update committing at
  its first firing at revision `R` (`callInv`, as before the extended model), `callInv_take` at return.

## The case P5 closed

`txnKeepW m`: a writing transaction (`txnReadonly` false) the handler's check does not refuse, which is not
`txnPlainK`. Until P5 (kvscw, #84, 2026-12-06) it was `txnPlain` that `txn.Commit.spec`'s update needed, which
Gen's IgnoreLease puts (`.putKeep`/`.putIgnVal _ none`) are not, and the case was a `sorry`; since P5 the update
takes `txnPlainK`, which every generated transaction is (`genIn_plainK`), so the case is empty
(`not_txnKeepW`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Inv
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallInDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenWire
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CloLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxLemmas
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client
open Classical

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- **The case `Apply`'s proof leaves open** (see the file header). -/
def txnKeepW (m : InM) : Prop :=
  m.kind = W64 3 ∧ txnRefusal (txW m) = none ∧ txn.txnReadonly (txW m) = false ∧
    ¬ txn.txnPlainK (txW m)

/-- **The case is empty** (kvscw P5, #84, 2026-12-06): a generated transaction is `txnPlainK`
(`genIn_plainK`), which `txn.Commit.spec`'s update admits since P5. -/
theorem not_txnKeepW (m : InM) (h : GenIn m) : ¬ txnKeepW m := by
  rintro ⟨hk, -, -, hp⟩
  exact hp (genIn_plainK m (genIn_chk m h hk).1)

theorem genIn_workIn (m : InM) (h : GenIn m) : WorkIn m := h.1.2.2.2.2.2.1

theorem genIn_kinds (m : InM) (h : GenIn m) :
    m.kind = W64 0 ∨ m.kind = W64 1 ∨ m.kind = W64 2 ∨ m.kind = W64 3 :=
  ign_cases m.kind ⟨h.1.1, h.1.2.1⟩

theorem isWriteL_k0 (m : InM) (hk : m.kind = W64 0) : isWriteL m = false := by
  have e1 : decide (m.kind = W64 1) = false := by rw [hk]; decide
  have e2 : decide (m.kind = W64 2) = false := by rw [hk]; decide
  have e3 : decide (m.kind = W64 3) = false := by rw [hk]; decide
  unfold isWriteL
  rw [e1, e2, e3]
  rfl

theorem isWriteL_k1 (m : InM) (hk : m.kind = W64 1) : isWriteL m = true := by
  have e1 : decide (m.kind = W64 1) = true := by rw [hk]; decide
  unfold isWriteL
  rw [e1]
  rfl

theorem isWriteL_k2 (m : InM) (hk : m.kind = W64 2) : isWriteL m = true := by
  have e1 : decide (m.kind = W64 1) = false := by rw [hk]; decide
  have e2 : decide (m.kind = W64 2) = true := by rw [hk]; decide
  unfold isWriteL
  rw [e1, e2]
  rfl

theorem ansOf_okT (ym : OutM) (h : ym.err = false) : ansOf ym = .ok ym := by
  simp [ansOf, h]

theorem ansOf_errT (ym : OutM) (h : ym.err = true) : ansOf ym = .err := by
  simp [ansOf, h]

/-- The handler's check does not refuse a generated transaction exactly when its branches are
(`txnRefusal_iff`). -/
theorem hbo_of (m : InM) (hchk : ChkOk m) (htm : tooManyOpsL m (topTxL m) (W64 128) = false)
    (hn : txnRefusal (txW m) = none) :
    ((branchOkL m (-1) m.thn).2 && (branchOkL m (-1) m.els).2) = true := by
  rw [txnRefusal_iff m hchk htm] at hn
  by_cases h : ((branchOkL m (-1) m.thn).2 && (branchOkL m (-1) m.els).2) = true
  · exact h
  · rw [if_neg h] at hn; cases hn

/-- A transaction with no write leaves the store, and says so. -/
theorem runTxL_noWrite (x : InM) (pre : List entry) (r : w64) :
    ∀ (t : TxM), txWritesL x t = false → ∀ (kvs : List entry),
      (runTxL x pre kvs r t).1 = kvs ∧ (runTxL x pre kvs r t).2.2.2.1 = false := by
  intro t
  induction hn : txMeasure x t using Nat.strongRecOn generalizing t with
  | _ n IH =>
  intro hw kvs
  rw [txWritesL_unfold, List.any_eq_false] at hw
  rw [runTxL_unfold]
  apply foldl_inv (fun b : RunAcc => b.1 = kvs ∧ b.2.2.2 = false) _ _ _ ⟨rfl, rfl⟩
  intro b op hmem hb
  have hop : op ∈ t.thn ++ t.els := by split at hmem <;> simp [hmem]
  have hp := hw op hop
  have h1 : op.Kind' ≠ W64 1 := by intro e; apply hp; simp [e]
  have h2 : op.Kind' ≠ W64 2 := by intro e; apply hp; simp [e]
  unfold runStepL
  rw [if_neg h1, if_neg h2]
  split
  · exact hb
  split
  · rename_i _ h3
    have hn3 : txWritesL x (nodeTxL x t.idx (sint.Z op.Sub')) = false := by
      cases hc : txWritesL x (nodeTxL x t.idx (sint.Z op.Sub'))
      · rfl
      · exfalso; apply hp; simp [h3, hc]
    have hlt : txMeasure x (nodeTxL x t.idx (sint.Z op.Sub')) < n := by
      rw [← hn]; exact txMeasure_lt x t _ (ne_of_mem_ite hmem)
    obtain ⟨e1, e2⟩ := IH _ hlt _ rfl hn3 b.1
    refine ⟨e1.trans hb.1, ?_⟩
    show Bool.or b.2.2.2 _ = false
    rw [hb.2, e2]
  · exact hb

/-- A transaction with no write has no flagged put to refuse. -/
theorem ignOkL_noWrite (x : InM) (pre : List entry) :
    ∀ (t : TxM), txWritesL x t = false → ignOkL x pre t = true := by
  intro t
  induction hn : txMeasure x t using Nat.strongRecOn generalizing t with
  | _ n IH =>
  intro hw
  rw [txWritesL_unfold, List.any_eq_false] at hw
  rw [ignOkL_unfold, List.all_eq_true]
  intro op hmem
  have hop : op ∈ t.thn ++ t.els := by split at hmem <;> simp [hmem]
  have hp := hw op hop
  have h1 : op.Kind' ≠ W64 1 := by intro e; apply hp; simp [e]
  rw [decide_eq_false h1]
  by_cases h3 : op.Kind' = W64 3
  · have hn3 : txWritesL x (nodeTxL x t.idx (sint.Z op.Sub')) = false := by
      cases hc : txWritesL x (nodeTxL x t.idx (sint.Z op.Sub'))
      · rfl
      · exfalso; apply hp; simp [h3, hc]
    have hlt : txMeasure x (nodeTxL x t.idx (sint.Z op.Sub')) < n := by
      rw [← hn]; exact txMeasure_lt x t _ (ne_of_mem_ite hmem)
    have := IH _ hlt _ rfl hn3
    rw [decide_eq_true h3, this]
    rfl
  · rw [decide_eq_false h3]
    rfl

/-- **A transaction the model does not write** (`isWriteL` false), not refused by the handler's check:
the model leaves the store and answers its revision. -/
theorem mrunL_noWrite (x : InM) (hk : x.kind = W64 3) (hw : isWriteL x = false)
    (htm : tooManyOpsL x (topTxL x) (W64 128) = false)
    (hbo : ((branchOkL x (-1) x.thn).2 && (branchOkL x (-1) x.els).2) = true) (st : GSt) :
    (mrunL x st).1 = st ∧ (mrunL x st).2.1.fail = W64 0 ∧ (mrunL x st).2.1.rev = st.rev := by
  have hw' : txWritesL x (topTxL x) = false := by
    have e1 : decide (x.kind = W64 1) = false := by rw [hk]; decide
    have e2 : decide (x.kind = W64 2) = false := by rw [hk]; decide
    have e3 : decide (x.kind = W64 3) = true := by rw [hk]; decide
    unfold isWriteL at hw
    rw [e1, e2, e3] at hw
    simpa using hw
  have hig := ignOkL_noWrite x st.kvs (topTxL x) hw'
  obtain ⟨e1, e2⟩ := runTxL_noWrite x st.kvs (st.rev + W64 1) (topTxL x) hw' st.kvs
  have htm' := htm; have hig' := hig
  simp only [topTxL] at htm' hig' e1 e2
  rw [Bool.and_eq_true] at hbo
  unfold mrunL
  rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
  simp only [htm', hig', hbo.1, hbo.2, topTxL, Bool.not_true, Bool.or_false, Bool.false_eq_true,
    ite_false, Bool.not_false, e1, e2]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl

/-- **A read** (a range, or a read-only transaction the handler's check does not refuse): the model
leaves the store and answers its revision. -/
theorem mrunL_read (m : InM) (hg : GenIn m) (hs : ¬ staticRef m)
    (hrd : m.kind = W64 0 ∨ (m.kind = W64 3 ∧ txn.txnReadonly (txW m) = true)) (st : GSt) :
    (mrunL m st).1 = st ∧ (mrunL m st).2.1.fail = W64 0 ∧ (mrunL m st).2.1.rev = st.rev := by
  rcases hrd with hk | ⟨hk, hro⟩
  · unfold mrunL
    rw [if_pos hk]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl
  · obtain ⟨hchk, htm⟩ := genIn_chk m hg hk
    have hn : txnRefusal (txW m) = none := Classical.byContradiction fun h => hs ⟨hk, h⟩
    exact mrunL_noWrite m hk (genIn_readonly_imp m hchk hk hro) htm (hbo_of m hchk htm hn) st

/-- A transaction the model does not write, not refused by the handler's check, leaves the store. -/
theorem mrunL_noWrite_st (m : InM) (hg : GenIn m) (hk : m.kind = W64 3) (hw : isWriteL m = false)
    (hn : txnRefusal (txW m) = none) (st : GSt) : (mrunL m st).1 = st := by
  obtain ⟨hchk, htm⟩ := genIn_chk m hg hk
  exact (mrunL_noWrite m hk hw htm (hbo_of m hchk htm hn) st).1

/-- An answer the model allows, when the model's answer is not a refusal, has the model's revision. -/
theorem outOkAt_rev (m : InM) (st : GSt) (ym : OutM) (h : outOkAt m st ym)
    (hf : (mrunL m st).2.1.fail = W64 0) : ym.rev = (mrunL m st).2.1.rev := by
  unfold outOkAt outEqualL at h
  by_cases h1 : ym.err = true ∨ (mrunL m st).2.1.err = true ∨ ym.fail ≠ (mrunL m st).2.1.fail
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  have hf' : ym.fail = W64 0 := by
    rw [← hf]
    exact Classical.byContradiction fun hne => h1 (Or.inr (Or.inr hne))
  rw [if_neg (by rw [hf']; exact fun h => h rfl)] at h
  exact Classical.byContradiction fun hne => by rw [if_pos hne] at h; cases h

/-- **The server's operation of a write input** (a put, a delete, a transaction): what `call`'s update
steps. -/
def opOfM (m : InM) : KVOp :=
  if m.kind = W64 1 then .put (putWireOf (opPutModel m.key m.val (putOptsM m.ign)))
  else if m.kind = W64 2 then .deleteRange (delW m.key m.end_)
  else .txn (txW m)

theorem opOfM_isKV (m : InM) : (opOfM m).isKV := by
  unfold opOfM
  split
  · trivial
  split <;> trivial

/-- **The server's step of a write is the model's**, at a good store. -/
theorem opOfM_state (m : InM) (hg : GenIn m) (hk0 : m.kind ≠ W64 0)
    (hr : m.kind = W64 3 → txnRefusal (txW m) = none) (σ : KVState) (hgood : GoodSt (gstOf σ))
    (hlz : leaseZ σ.kvs) :
    gstOf (kvOpStep (opOfM m) σ) = (mrunL m (gstOf σ)).1 := by
  rcases genIn_kinds m hg with hk | hk | hk | hk
  · exact absurd hk hk0
  · unfold opOfM
    rw [if_pos hk, mrunL_putIn_kind m _ hk, mrunL_putIn σ _ _ _ _ (genIn_put m hg hk).1]
  · unfold opOfM
    rw [if_neg (by rw [hk]; decide), if_pos hk, mrunL_delIn_kind m _ hk,
      mrunL_delIn σ _ _ _ (genIn_del m hg hk).1 (goodSt_len σ hgood)]
  · unfold opOfM
    rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    obtain ⟨hchk, htm⟩ := genIn_chk m hg hk
    have hbo := hbo_of m hchk htm (hr hk)
    by_cases hig : ignOkL m (gstOf σ).kvs (topTxL m) = true
    · exact (mrunL_txn_state m hchk hk σ (keysIn_of_goodSt σ hgood) hlz htm hbo hig).1.symm
    · have hrf : txnRefusedAt (txW m) σ := (txnRefusedAt_iff m hchk σ hlz).2 (by simpa using hig)
      obtain ⟨h1, h2⟩ := mrunL_txn_knf m hchk hk σ hlz htm hbo hrf
      rw [h2, h1]

/-- **A commit's model step**: from `reach c₀`, through a configuration `c` it reaches, `(m, a)` steps
to a set holding every configuration `c₁` reaches. -/
theorem tSeq_of_step (c₀ c c₁ : MC) (m : InM) (a : linkv.Ans OutM) (hr : linkv.PReach TS c₀ c)
    (hT : TStep c m a c₁) :
    ∃ u, tSeq.step (reach c₀) (m, a) = some u ∧ ∀ c', reach c₁ c' → u c' := by
  have hp : ∀ c', reach c₁ c' → tpost (reach c₀) m a c' := fun c' hc' => by
    unfold tpost
    exact ⟨c₀, c, c₁, linkv.PReach.refl _, hr, hT, hc'⟩
  refine ⟨tpost (reach c₀) m a, ?_, hp⟩
  simp only [tSeq]
  rw [if_pos ⟨c₁, hp c₁ (linkv.PReach.refl _)⟩]

/-! ### The invariant's relation at the commits -/

/-- **A key-value operation keeps `lease-zero`** (`LinkvOk.lz`): it keeps the lease table, and with none
granted a put of a lease is refused (`leaseMissing`), a put keeping its key's lease keeps `0`
(`liveSt_srvOps` at no lease). -/
theorem lz_step (op : KVOp) (hop : op.isKV) (σ : KVState) (h : σ.leases = [] ∧ leaseZ σ.kvs) :
    (kvOpStep op σ).leases = [] ∧ leaseZ (kvOpStep op σ).kvs := by
  have hl : (kvOpStep op σ).leases = [] := by rw [kvOpStep_leases_isKV op hop]; exact h.1
  refine ⟨hl, ?_⟩
  have hids : σ.leases.ids = [] := by rw [h.1]; rfl
  have hs : liveSt σ.leases.ids σ.kvs := fun v hv => Or.inl (h.2 v hv)
  suffices hl' : liveSt σ.leases.ids (kvOpStep op σ).kvs by
    intro v hv
    rcases hl' v hv with h0 | hm
    · exact h0
    · rw [hids] at hm; cases hm
  cases op with
  | put o =>
    simp only [kvOpStep]
    split
    · exact hs
    rename_i hm
    split
    · exact hs
    rw [KVState.commit_kvs _ _ (List.cons_ne_nil _ _)]
    refine liveSt_applyChanges _ _ hs ?_
    intro c hc k v l he
    simp only [List.mem_singleton] at hc
    subst hc
    unfold txn.putChangeOf at he
    cases he
    unfold txn.putLeaseOf
    split
    · exact liveSt_findKey hs _
    · by_cases h0 : o.leaseID = W64 0
      · exact Or.inl h0
      · exact Or.inr (Classical.byContradiction fun hn => hm ⟨h0, hn⟩)
  | range o => exact hs
  | deleteRange o =>
    simp only [kvOpStep]
    by_cases hc : txn.delChanges σ.kvs o = []
    · rw [hc]; exact hs
    · rw [KVState.commit_kvs _ _ hc]
      exact liveSt_dels hs _ _ (fun c hc => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc; exact ⟨_, rfl⟩)
  | txn t =>
    simp only [kvOpStep]
    split
    · rename_i hp
      by_cases hc : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1 = []
      · rw [hc]; exact hs
      · rw [KVState.commit_kvs _ _ hc]
        unfold txn.srvRunTxn
        exact liveSt_srvOps σ.kvs σ.leases.ids _ σ.kvs _ hs hp.2
    · exact hs
  | leaseGrant _ _ => simp [KVOp.isKV] at hop
  | leaseRevoke _ => simp [KVOp.isKV] at hop

theorem linkvOk_collapse {c₀ : MC} {σ : KVState} {M : GMap Nat InM} {nx : Nat}
    (H : LinkvOk c₀ σ M nx) : LinkvOk ⟨gstOf σ, pendIns M⟩ σ M nx :=
  ⟨H.good, H.fresh, H.gen, .refl _, H.lz⟩

theorem linkvOk_step {c₀ : MC} {σ : KVState} {M : GMap Nat InM} {nx : Nat}
    (H : LinkvOk c₀ σ M nx) (m : InM) (hw : WorkIn m) (σ' : KVState)
    (hst : gstOf σ' = (mrunL m (gstOf σ)).1) (hlz : σ'.leases = [] ∧ leaseZ σ'.kvs) :
    LinkvOk ⟨gstOf σ', pendIns M⟩ σ' M nx :=
  ⟨by rw [hst]; exact mrunL_good m hw _ H.good, H.fresh, H.gen, .refl _, hlz⟩

theorem linkvOk_same {c₀ : MC} {σ : KVState} {M : GMap Nat InM} {nx : Nat}
    (H : LinkvOk c₀ σ M nx) (σ' : KVState) (hst : gstOf σ' = gstOf σ)
    (hlz : σ'.leases = [] ∧ leaseZ σ'.kvs) : LinkvOk c₀ σ' M nx :=
  ⟨by rw [hst]; exact H.good, H.fresh, H.gen, by rw [hst]; exact H.cfg, hlz⟩

theorem linkvOk_errW {c₀ : MC} {σ : KVState} {M : GMap Nat InM} {nx : Nat}
    (H : LinkvOk c₀ σ M nx) (m : InM) (hg : GenIn m) :
    LinkvOk ⟨gstOf σ, m :: pendIns M⟩ σ (GMap.insert nx m M) (nx + 1) := by
  refine ⟨H.good, ?_, ?_, ?_, H.lz⟩
  · intro n hn
    show (GMap.insert nx m M) !! n = none
    rw [GMap.lookup_insert_ne _ _ (by omega)]
    exact H.fresh n (by omega)
  · intro n j hn
    by_cases e : nx = n
    · subst e
      have : (GMap.insert nx m M) !! nx = some m := GMap.lookup_insert _ _ _
      rw [this] at hn
      cases hn
      exact hg
    · have : (GMap.insert nx m M) !! n = M !! n := GMap.lookup_insert_ne _ _ e
      rw [this] at hn
      exact H.gen n j hn
  · exact linkv.PReach.single (linkv.PSilent.perm _ _
      (pendIns_insert M nx m (H.fresh nx (Nat.le_refl _))))

theorem linkvOk_pend {c₀ : MC} {σ : KVState} {M : GMap Nat InM} {nx : Nat}
    (H : LinkvOk c₀ σ M nx) (n : Nat) (m : InM) (hn : M !! n = some m) (σ' : KVState)
    (hst : gstOf σ' = (mrunL m (gstOf σ)).1) (hlz : σ'.leases = [] ∧ leaseZ σ'.kvs) :
    LinkvOk c₀ σ' (GMap.delete n M) nx := by
  have hg := H.gen n m hn
  refine ⟨by rw [hst]; exact mrunL_good m (genIn_workIn m hg) _ H.good, ?_, ?_, ?_, hlz⟩
  · intro k hk
    show (GMap.delete n M) !! k = none
    by_cases e : n = k
    · subst e; exact GMap.lookup_delete _ _
    · rw [GMap.lookup_delete_ne _ e]; exact H.fresh k hk
  · intro k j hk
    by_cases e : n = k
    · subst e
      have : (GMap.delete n M) !! n = none := GMap.lookup_delete _ _
      rw [this] at hk; cases hk
    · have : (GMap.delete n M) !! k = M !! k := GMap.lookup_delete_ne _ e
      rw [this] at hk
      exact H.gen k j hk
  · have hd := pendIns_delete M n m hn
    have ha : linkv.PSilent TS ⟨gstOf σ, m :: pendIns (GMap.delete n M)⟩
        ⟨(TS.step m (gstOf σ)).1, (m :: pendIns (GMap.delete n M)).erase m⟩ :=
      linkv.PSilent.apply _ m List.mem_cons_self
    have e2 : (TS.step m (gstOf σ)).1 = gstOf σ' := hst.symm
    rw [e2, List.erase_cons_head] at ha
    exact H.cfg.trans (.step (linkv.PSilent.perm _ _ hd.symm) (.single ha))

end pure

/-! ## The continuations and the updates -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **The continuation after a commit** from `S` to `S'` (`decApplySpec`'s, see the file header). -/
def linK (i : GoInterface) (Φ : val → IProp GF) (S S' : linkv.PSet GSt InM) : IProp GF :=
  iprop(∀ (o : GoInterface) (d : InM × linkv.Ans OutM),
    txnDOk i o d ∗ ⌜∃ u, tSeq.step S d = some u ∧ ∀ c, S' c → u c⌝ ∗ levelTok 0 -∗ Φ #o)

/-- **`lintest`'s linearization point** (the atomic triple's update, its `▷` stripped). -/
def linU (γ : LinkvNames) (i : GoInterface) (Φ : val → IProp GF) : IProp GF :=
  iprop(|={⊤ \ linkvE, ∅}=> ∃ S, linkvState γ S ∗ ∀ S', linkvState γ S' -∗
    |={∅, ⊤ \ linkvE}=> linK i Φ S S')

/-- **The continuation after a commit**, for any answer the model allows `m` at the store `st`. -/
def contOk (i : GoInterface) (m : InM) (Φ : val → IProp GF) (st : GSt) : IProp GF :=
  iprop(∀ (o : GoInterface) (ym : OutM), txnDOk i o (m, .ok ym) -∗ ⌜outOkAt m st ym⌝ -∗
    levelTok 0 -∗ Φ #o)

/-- **The continuation after a commit**, for a failed call's answer. -/
def contErr (i : GoInterface) (m : InM) (Φ : val → IProp GF) : IProp GF :=
  iprop(∀ o : GoInterface, txnDOk i o (m, .err) -∗ levelTok 0 -∗ Φ #o)

/-- **A write's result** at its firing at `σ`: the state good, the continuation for the answers the model
allows at it. -/
def wQ (i : GoInterface) (m : InM) (Φ : val → IProp GF) (σ : KVState) : IProp GF :=
  iprop(⌜GoodSt (gstOf σ) ∧ leaseZ σ.kvs⌝ ∗ contOk i m Φ (gstOf σ))

/-- **A read's result** at a firing at `σ`: the state good and with room, and, at revision `R`, the
commit bit holds it. -/
def readQ (γc : GName) (R : w64) (σ : KVState) : IProp GF :=
  iprop(⌜GoodSt (gstOf σ) ∧ kvRoom σ ∧ leaseZ σ.kvs⌝ ∗
    (⌜σ.rev = uint.nat R⌝ → dghostVar γc DFrac.discard (some σ)))

/-- **A read's call invariant** (see the file header), for the input `i` holding `m`, the revision
prophesied `R`, the continuation `Φ`. -/
def callInv (γ : LinkvNames) (γc γt : GName) (i : GoInterface) (m : InM) (R : w64)
    (Φ : val → IProp GF) : IProp GF :=
  inv callN iprop(
    (linU γ i Φ ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option KVState)) ∨
    (∃ σ : KVState, dghostVar γc DFrac.discard (some σ) ∗
      ghostMapElem γ.r (uint.nat R) DFrac.discard σ ∗
      (contOk i m Φ (gstOf σ) ∨ dghostVar γt (DFrac.own 1) ())))

instance callInv_persistent (γ : LinkvNames) (γc γt : GName) (i : GoInterface) (m : InM) (R : w64)
    (Φ : val → IProp GF) : Persistent (callInv γ γc γt i m R Φ) := by
  unfold callInv; infer_instance

end defs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-! ### The continuations -/

theorem contOk_of (i : GoInterface) (m : InM) (Φ : val → IProp GF) (c₀ c₁ : MC) (st : GSt)
    (P : List InM) (hr : linkv.PReach TS c₀ ⟨st, P⟩) (hc : c₁ = ⟨(mrunL m st).1, P⟩) :
    linK (GF := GF) i Φ (reach c₀) (reach c₁) ⊢ contOk i m Φ st := by
  iintro Hk
  iunfold contOk
  iintro %o %ym #Hd %ho Hlt
  have hT : TStep ⟨st, P⟩ m (.ok ym) c₁ := by rw [hc]; exact TStep.ok ⟨st, P⟩ m ym ho
  obtain ⟨u, hu, hsub⟩ := tSeq_of_step c₀ ⟨st, P⟩ c₁ m (.ok ym) hr hT
  iunfold linK at Hk
  iapply Hk $$ %o %(m, linkv.Ans.ok ym)
  iframe Hd Hlt
  ipureintro; exact ⟨u, hu, hsub⟩

theorem contErr_of (i : GoInterface) (m : InM) (Φ : val → IProp GF) (c₀ c c₁ : MC)
    (hr : linkv.PReach TS c₀ c) (hT : TStep c m .err c₁) :
    linK (GF := GF) i Φ (reach c₀) (reach c₁) ⊢ contErr i m Φ := by
  iintro Hk
  iunfold contErr
  iintro %o #Hd Hlt
  obtain ⟨u, hu, hsub⟩ := tSeq_of_step c₀ c c₁ m .err hr hT
  iunfold linK at Hk
  iapply Hk $$ %o %(m, (linkv.Ans.err : linkv.Ans OutM))
  iframe Hd Hlt
  ipureintro; exact ⟨u, hu, hsub⟩

/-- An output's error flag and revision are its model's. -/
theorem outOwn_fields (y : Output) (ym : OutM) :
    outOwn (GF := GF) y ym ⊢ ⌜y.Err' = ym.err ∧ y.Rev' = ym.rev⌝ := by
  iintro H
  iunfold outOwn at H
  icases H with ⟨%h, -, -⟩
  ipureintro; exact ⟨h.1, h.2.2.1⟩

/-- A decoding of `Apply`'s input and output. -/
theorem txnDOk_intro (x : Input) (y : Output) (m : InM) (ym : OutM) (a : linkv.Ans OutM)
    (ha : ansOf ym = a) (hw : WorkIn m) :
    inOwn (GF := GF) x m ∗ outOwn y ym ⊢ txnDOk (boxIn x) (boxOut y) (m, a) := by
  iintro ⟨#Hx, #Hy⟩
  iunfold txnDOk
  iexists x, y, ym
  isplitr
  · ipureintro; exact ⟨rfl, rfl, ha, hw⟩
  isplitl []
  · iexact Hx
  · iexact Hy

/-! ### The commits made before the call -/

/-- **A write whose prophecy says error** commits at once, as pending, with the pending write's
token. -/
theorem errW_commit (γ : LinkvNames) (γk : KVNames) (i : GoInterface) (m : InM) (hg : GenIn m)
    (hw : isWriteL m = true) (Φ : val → IProp GF) :
    linkvInv (GF := GF) γ γk ∗ linU γ i Φ ⊢
      |={⊤}=> ∃ n : Nat, contErr i m Φ ∗ pendTok γ n m := by
  have HE := linkvE_mask_top
  iintro ⟨#Hinv, HU⟩
  iunfold linkvInv at Hinv
  iinv Hinv with >Hi Hclose
  iunfold linkvInvBody at Hi
  icases Hi with ⟨%c₀, %σ, %M, %nx, Hh, Hσ, HM, Hrv, %Hok⟩
  imod (fupd_mask_subseteq HE) with Hclose3
  iunfold linU at HU
  imod HU with ⟨%S0, HS, HU⟩
  iunfold linkvState at HS
  icases HS with ⟨%c0', Hh0, %HS0⟩
  ihave %Heq := ghostVar_agree γ.h c₀ (1 : Qp).half c0' (1 : Qp).half $$ Hh Hh0
  subst Heq HS0
  imod ghostVar_update_halves (⟨gstOf σ, m :: pendIns M⟩ : MC) γ.h c₀ c₀ $$ Hh Hh0
    with ⟨Hh, Hh0⟩
  imod ghost_map_insert nx m (Hok.fresh nx (Nat.le_refl _)) $$ HM with ⟨HM, Htok⟩
  imod HU $$ %(reach ⟨gstOf σ, m :: pendIns M⟩) [Hh0] with Hk
  · iunfold linkvState
    iexists (⟨gstOf σ, m :: pendIns M⟩ : MC)
    iframe Hh0
    ipureintro; rfl
  imod Hclose3 with -
  imod Hclose $$ [Hh Hσ HM Hrv] with -
  · inext
    iunfold linkvInvBody
    iexists (⟨gstOf σ, m :: pendIns M⟩ : MC), σ, GMap.insert nx m M, nx + 1
    iframe
    ipureintro; exact linkvOk_errW Hok m hg
  imodintro
  iexists nx
  isplitl [Hk]
  · iapply contErr_of i m Φ c₀ ⟨gstOf σ, pendIns M⟩ _ Hok.cfg (TStep.errW _ m hw)
    iexact Hk
  · iunfold pendTok
    iexact Htok

/-- **A read (`isWriteL` false) whose prophecy says error** commits at once. -/
theorem errR_commit (γ : LinkvNames) (γk : KVNames) (i : GoInterface) (m : InM)
    (hw : isWriteL m = false) (Φ : val → IProp GF) :
    linkvInv (GF := GF) γ γk ∗ linU γ i Φ ⊢ |={⊤}=> contErr i m Φ := by
  have HE := linkvE_mask_top
  iintro ⟨#Hinv, HU⟩
  iunfold linkvInv at Hinv
  iinv Hinv with >Hi Hclose
  iunfold linkvInvBody at Hi
  icases Hi with ⟨%c₀, %σ, %M, %nx, Hh, Hσ, HM, Hrv, %Hok⟩
  imod (fupd_mask_subseteq HE) with Hclose3
  iunfold linU at HU
  imod HU with ⟨%S0, HS, HU⟩
  iunfold linkvState at HS
  icases HS with ⟨%c0', Hh0, %HS0⟩
  ihave %Heq := ghostVar_agree γ.h c₀ (1 : Qp).half c0' (1 : Qp).half $$ Hh Hh0
  subst Heq HS0
  imod ghostVar_update_halves (⟨gstOf σ, pendIns M⟩ : MC) γ.h c₀ c₀ $$ Hh Hh0 with ⟨Hh, Hh0⟩
  imod HU $$ %(reach ⟨gstOf σ, pendIns M⟩) [Hh0] with Hk
  · iunfold linkvState
    iexists (⟨gstOf σ, pendIns M⟩ : MC)
    iframe Hh0
    ipureintro; rfl
  imod Hclose3 with -
  imod Hclose $$ [Hh Hσ HM Hrv] with -
  · inext
    iunfold linkvInvBody
    iexists (⟨gstOf σ, pendIns M⟩ : MC), σ, M, nx
    iframe
    ipureintro; exact linkvOk_collapse Hok
  imodintro
  iapply contErr_of i m Φ c₀ ⟨gstOf σ, pendIns M⟩ _ Hok.cfg (TStep.errR _ m hw)
  iexact Hk

/-- **An operation the model leaves the store at, prophecy `ok`** (a transaction the handler's check
refuses) commits at once. -/
theorem okNow_commit (γ : LinkvNames) (γk : KVNames) (i : GoInterface) (m : InM)
    (hst : ∀ st, (mrunL m st).1 = st) (Φ : val → IProp GF) :
    linkvInv (GF := GF) γ γk ∗ linU γ i Φ ⊢ |={⊤}=> ∃ st : GSt, contOk i m Φ st := by
  have HE := linkvE_mask_top
  iintro ⟨#Hinv, HU⟩
  iunfold linkvInv at Hinv
  iinv Hinv with >Hi Hclose
  iunfold linkvInvBody at Hi
  icases Hi with ⟨%c₀, %σ, %M, %nx, Hh, Hσ, HM, Hrv, %Hok⟩
  imod (fupd_mask_subseteq HE) with Hclose3
  iunfold linU at HU
  imod HU with ⟨%S0, HS, HU⟩
  iunfold linkvState at HS
  icases HS with ⟨%c0', Hh0, %HS0⟩
  ihave %Heq := ghostVar_agree γ.h c₀ (1 : Qp).half c0' (1 : Qp).half $$ Hh Hh0
  subst Heq HS0
  imod ghostVar_update_halves (⟨gstOf σ, pendIns M⟩ : MC) γ.h c₀ c₀ $$ Hh Hh0 with ⟨Hh, Hh0⟩
  imod HU $$ %(reach ⟨gstOf σ, pendIns M⟩) [Hh0] with Hk
  · iunfold linkvState
    iexists (⟨gstOf σ, pendIns M⟩ : MC)
    iframe Hh0
    ipureintro; rfl
  imod Hclose3 with -
  imod Hclose $$ [Hh Hσ HM Hrv] with -
  · inext
    iunfold linkvInvBody
    iexists (⟨gstOf σ, pendIns M⟩ : MC), σ, M, nx
    iframe
    ipureintro; exact linkvOk_collapse Hok
  imodintro
  iexists gstOf σ
  iapply contOk_of i m Φ c₀ ⟨gstOf σ, pendIns M⟩ (gstOf σ) (pendIns M) Hok.cfg (by rw [hst])
  iexact Hk

/-! ### The updates the server fires -/

/-- **A write whose prophecy says `ok`** (see the file header). -/
theorem write_ok_au (γ : LinkvNames) (γk : KVNames) (i : GoInterface) (m : InM) (op : KVOp)
    (hop : op.isKV) (hw : WorkIn m)
    (hst : ∀ σ, GoodSt (gstOf σ) → leaseZ σ.kvs → gstOf (kvOpStep op σ) = (mrunL m (gstOf σ)).1)
    (Φ : val → IProp GF) :
    linkvInv (GF := GF) γ γk ∗ linU γ i Φ ⊢ kvOpAu1 γk op (wQ i m Φ) := by
  have Hm := linkvInvN_mask
  have HE := linkvE_mask
  iintro ⟨#Hinv, HU⟩
  unfold kvOpAu1 kvAu1
  iunfold linkvInv at Hinv
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold linkvInvBody at Hi
  icases Hi with ⟨%c₀, %σ, %M, %nx, Hh, Hσ, HM, Hrv, %Hok⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑linkvInvN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hh Hσ HM Hrv] with -
    · inext
      iunfold linkvInvBody
      iexists c₀, σ, M, nx
      iframe
      ipureintro; exact Hok
    imodintro
    iexact HU
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    imod (revOwn_step γ op σ hop) $$ Hrv with Hrv
    imod (fupd_mask_subseteq HE) with Hclose3
    iunfold linU at HU
    imod HU with ⟨%S0, HS, HU⟩
    iunfold linkvState at HS
    icases HS with ⟨%c0', Hh0, %HS0⟩
    ihave %Heq := ghostVar_agree γ.h c₀ (1 : Qp).half c0' (1 : Qp).half $$ Hh Hh0
    subst Heq HS0
    imod ghostVar_update_halves (⟨gstOf (kvOpStep op σ), pendIns M⟩ : MC) γ.h c₀ c₀ $$ Hh Hh0
      with ⟨Hh, Hh0⟩
    imod HU $$ %(reach ⟨gstOf (kvOpStep op σ), pendIns M⟩) [Hh0] with Hk
    · iunfold linkvState
      iexists (⟨gstOf (kvOpStep op σ), pendIns M⟩ : MC)
      iframe Hh0
      ipureintro; rfl
    imod Hclose3 with -
    imod Hclose $$ [Hh Hσ HM Hrv] with -
    · inext
      iunfold linkvInvBody
      iexists (⟨gstOf (kvOpStep op σ), pendIns M⟩ : MC), kvOpStep op σ, M, nx
      iframe
      ipureintro; exact linkvOk_step Hok m hw _ (hst σ Hok.good Hok.lz.2) (lz_step op hop σ Hok.lz)
    imodintro
    iunfold wQ
    isplitr
    · ipureintro; exact ⟨Hok.good, Hok.lz.2⟩
    iapply contOk_of i m Φ c₀ ⟨gstOf (kvOpStep op σ), pendIns M⟩ (gstOf σ) (pendIns M) Hok.cfg
      (by rw [hst σ Hok.good Hok.lz.2])
    iexact Hk

/-- **A pending write's update** (see the file header): at its firing (if ever) the write takes
effect, its token consumed; the library's state does not move (`linkvOk_pend`). -/
theorem write_pend_au (γ : LinkvNames) (γk : KVNames) (n : Nat) (m : InM) (op : KVOp)
    (hop : op.isKV)
    (hst : ∀ σ, GoodSt (gstOf σ) → leaseZ σ.kvs → gstOf (kvOpStep op σ) = (mrunL m (gstOf σ)).1) :
    linkvInv γ γk ∗ pendTok γ n m ⊢ kvOpAu1 (GF := GF) γk op (fun _ => iprop(True)) := by
  have Hm := linkvInvN_mask
  iintro ⟨#Hinv, Htok⟩
  unfold kvOpAu1 kvAu1
  iunfold linkvInv at Hinv
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold linkvInvBody at Hi
  icases Hi with ⟨%c₀, %σ, %M, %nx, Hh, Hσ, HM, Hrv, %Hok⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑linkvInvN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hh Hσ HM Hrv] with -
    · inext
      iunfold linkvInvBody
      iexists c₀, σ, M, nx
      iframe
      ipureintro; exact Hok
    imodintro
    iexact Htok
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    imod (revOwn_step γ op σ hop) $$ Hrv with Hrv
    iunfold pendTok at Htok
    ihave %Hn := ghost_map_lookup $$ HM Htok
    imod ghost_map_delete $$ HM Htok with HM
    imod Hclose $$ [Hh Hσ HM Hrv] with -
    · inext
      iunfold linkvInvBody
      iexists c₀, kvOpStep op σ, GMap.delete n M, nx
      iframe
      ipureintro; exact linkvOk_pend Hok n m Hn _ (hst σ Hok.good Hok.lz.2) (lz_step op hop σ Hok.lz)
    imodintro
    itrivial

/-- **A failed operation's update the model does not see** (see the file header): its firing changes
nothing the model sees. -/
theorem noop_au (γ : LinkvNames) (γk : KVNames) (op : KVOp) (hop : op.isKV)
    (hst : ∀ σ, GoodSt (gstOf σ) → leaseZ σ.kvs → gstOf (kvOpStep op σ) = gstOf σ) :
    linkvInv γ γk ⊢ kvOpAu1 (GF := GF) γk op (fun _ => iprop(True)) := by
  have Hm := linkvInvN_mask
  iintro #Hinv
  unfold kvOpAu1 kvAu1
  iunfold linkvInv at Hinv
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold linkvInvBody at Hi
  icases Hi with ⟨%c₀, %σ, %M, %nx, Hh, Hσ, HM, Hrv, %Hok⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑linkvInvN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hh Hσ HM Hrv] with -
    · inext
      iunfold linkvInvBody
      iexists c₀, σ, M, nx
      iframe
      ipureintro; exact Hok
    imodintro
    iempintro
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    imod (revOwn_step γ op σ hop) $$ Hrv with Hrv
    imod Hclose $$ [Hh Hσ HM Hrv] with -
    · inext
      iunfold linkvInvBody
      iexists c₀, kvOpStep op σ, M, nx
      iframe
      ipureintro; exact linkvOk_same Hok _ (hst σ Hok.good Hok.lz.2) (lz_step op hop σ Hok.lz)
    imodintro
    itrivial

/-- **A read whose prophecies say `ok` at revision `R`** (see the file header): the read update the
server fires at every committed state from the read index on. At a firing at a state of revision `R`,
if `lintest`'s update is not yet committed, it commits (the model leaves the store: `hro`), and the
commit bit records the state; a later firing at revision `R` sees the same state (the revisions' map)
and does nothing. Either way the result says the state is good and the bit holds it. -/
theorem read_ok_au (γ : LinkvNames) (γk : KVNames) (γc γt : GName) (i : GoInterface) (m : InM)
    (hro : ∀ st, (mrunL m st).1 = st) (R : w64) (Φ : val → IProp GF) :
    linkvInv (GF := GF) γ γk ∗ callInv γ γc γt i m R Φ ⊢ kvReadAu γk (readQ γc R) := by
  have Hm := linkvInvN_mask
  have Hcm := callN_mask
  have HE := linkvE_mask_call
  iintro ⟨#Hinv, #Hc⟩
  unfold kvReadAu kvAu
  imodintro
  iauintro
  unfold atomic_acc
  iunfold linkvInv at Hinv
  iinv Hinv with >Hi Hclose
  iunfold linkvInvBody at Hi
  icases Hi with ⟨%c₀, %σ, %M, %nx, Hh, Hσ, HM, Hrv, %Hok⟩
  ihave ⟨Hrv, #Hel⟩ := revOwn_elem γ σ $$ Hrv
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑linkvInvN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hh Hσ HM Hrv] with -
    · inext
      iunfold linkvInvBody
      iexists c₀, σ, M, nx
      iframe
      ipureintro; exact Hok
    imodintro
    iempintro
  · iintro ⟨Hσ, %Hroom⟩
    imod Hclose2 with -
    by_cases Hrev : σ.rev = uint.nat R
    · unfold callInv
      iinv Hc with Hci Hclosec
      icases Hci with (⟨HU, >Hlc, >Hγc⟩ | ⟨%σ0, >#Hv, >#HL, Hrest⟩)
      · -- the first firing at revision `R`: commit
        imod lc_fupd_elim_later $$ Hlc HU with HU
        imod (fupd_mask_subseteq HE) with Hclose3
        iunfold linU at HU
        imod HU with ⟨%S0, HS, HU⟩
        iunfold linkvState at HS
        icases HS with ⟨%c0', Hh0, %HS0⟩
        ihave %Heq := ghostVar_agree γ.h c₀ (1 : Qp).half c0' (1 : Qp).half $$ Hh Hh0
        subst Heq HS0
        imod ghostVar_update_halves (⟨gstOf σ, pendIns M⟩ : MC) γ.h c₀ c₀ $$ Hh Hh0
          with ⟨Hh, Hh0⟩
        imod HU $$ %(reach ⟨gstOf σ, pendIns M⟩) [Hh0] with Hk
        · iunfold linkvState
          iexists (⟨gstOf σ, pendIns M⟩ : MC)
          iframe Hh0
          ipureintro; rfl
        ihave HK := contOk_of i m Φ c₀ ⟨gstOf σ, pendIns M⟩ (gstOf σ) (pendIns M) Hok.cfg
          (by rw [hro]) $$ Hk
        imod Hclose3 with -
        imod dghostVar_update (some σ) γc none $$ Hγc with Hγc
        imod dghostVar_persist γc 1 _ $$ Hγc with #Hγc
        imod Hclosec $$ [HK] with -
        · inext
          iright
          iexists σ
          rw [← Hrev]
          iframe Hγc Hel
          ileft
          iexact HK
        imod Hclose $$ [Hh Hσ HM Hrv] with -
        · inext
          iunfold linkvInvBody
          iexists (⟨gstOf σ, pendIns M⟩ : MC), σ, M, nx
          iframe
          ipureintro; exact linkvOk_collapse Hok
        imodintro
        imodintro
        unfold readQ
        isplitr
        · ipureintro; exact ⟨Hok.good, Hroom, Hok.lz.2⟩
        iintro %_
        iexact Hγc
      · -- a later firing at revision `R`: the same state, nothing to do
        ihave %HLe := ghostMapElem_agree (uint.nat R) γ.r _ _ _ _ $$ HL [Hel]
        · rw [← Hrev]; iexact Hel
        subst HLe
        imod Hclosec $$ [Hrest] with -
        · inext
          iright
          iexists σ0
          iframe Hv HL Hrest
        imod Hclose $$ [Hh Hσ HM Hrv] with -
        · inext
          iunfold linkvInvBody
          iexists c₀, σ0, M, nx
          iframe
          ipureintro; exact Hok
        imodintro
        imodintro
        unfold readQ
        isplitr
        · ipureintro; exact ⟨Hok.good, Hroom, Hok.lz.2⟩
        iintro %_
        iexact Hv
    · imod Hclose $$ [Hh Hσ HM Hrv] with -
      · inext
        iunfold linkvInvBody
        iexists c₀, σ, M, nx
        iframe
        ipureintro; exact Hok
      imodintro
      imodintro
      unfold readQ
      isplitr
      · ipureintro; exact ⟨Hok.good, Hroom, Hok.lz.2⟩
      iintro %H
      exact absurd H Hrev

/-- **`Apply` takes the continuation** after the reply: the commit bit holds `σ`, so the call
invariant is on its committed side, its continuation still there (`Apply` holds the token). -/
theorem callInv_take (γ : LinkvNames) (γc γt : GName) (i : GoInterface) (m : InM) (R : w64)
    (Φ : val → IProp GF) (σ : KVState) :
    callInv (GF := GF) γ γc γt i m R Φ ∗ dghostVar γc DFrac.discard (some σ) ∗
      dghostVar γt (DFrac.own 1) () ∗ £ 1 ⊢ |={⊤}=> contOk i m Φ (gstOf σ) := by
  iintro ⟨#Hc, #Hv, Htok, Hlc⟩
  unfold callInv
  iinv Hc with Hci Hclosec
  icases Hci with (⟨-, -, >Hγc⟩ | ⟨%σ', >#Hv', >#HL, Hrest⟩)
  · ihave %Hbad := dghostVar_valid_2 γc _ _ _ _ $$ Hv Hγc
    exfalso
    cases Hbad.2
  · ihave %Hvv := dghostVar_agree γc _ _ _ _ $$ Hv Hv'
    simp only [Option.some.injEq] at Hvv
    subst Hvv
    imod lc_fupd_elim_later $$ Hlc Hrest with Hrest
    icases Hrest with (HΦ | Htok')
    · imod Hclosec $$ [Htok] with -
      · inext
        iright
        iexists σ
        iframe Hv HL
        iright
        iexact Htok
      imodintro
      iexact HΦ
    · ihave %Hbad := dghostVar_valid_2 γt _ _ _ _ $$ Htok Htok'
      exfalso
      have h := DFrac.valid_own_op Hbad.1
      exact absurd h (by decide)

/-! ### `call`'s updates and results, by kind -/

/-- A write's update (`kvOpAu1` of its operation) is `call`'s. -/
theorem callUpd_write (γk : KVNames) (m : InM) (Q : KVState → IProp GF) (hg : GenIn m)
    (hk0 : m.kind ≠ W64 0)
    (h3 : m.kind = W64 3 → txn.txnReadonly (txW m) = false ∧ txn.txnPlainK (txW m)) :
    kvOpAu1 γk (opOfM m) Q ⊢ callUpdM γk m Q := by
  rcases genIn_kinds m hg with hk | hk | hk | hk
  · exact absurd hk hk0
  · have e : opOfM m = .put (putWireOf (opPutModel m.key m.val (putOptsM m.ign))) := by
      unfold opOfM; rw [if_pos hk]
    rw [e]
    unfold callUpdM kvOpAu1 kvAu1
    rw [if_neg hk0, if_pos hk]
  · have e : opOfM m = .deleteRange (delW m.key m.end_) := by
      unfold opOfM; rw [if_neg (by rw [hk]; decide), if_pos hk]
    rw [e]
    unfold callUpdM kvOpAu1 kvAu1
    rw [if_neg hk0, if_neg (by rw [hk]; decide), if_pos hk]
  · have e : opOfM m = .txn (txW m) := by
      unfold opOfM; rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    rw [e]
    unfold callUpdM kvOpAu1 kvAu1 txnUpd
    rw [if_neg hk0, if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    iintro H
    iright
    iright
    iright
    isplitr
    · ipureintro; exact h3 hk
    iexact H

/-- A read's persistent update is `call`'s. -/
theorem callUpd_read (γk : KVNames) (m : InM) (Q : KVState → IProp GF)
    (hrd : m.kind = W64 0 ∨
      (m.kind = W64 3 ∧ txn.txnReadonly (txW m) = true ∧ txn.txnServedLocally (txW m) = false)) :
    kvReadAu γk Q ⊢ callUpdM γk m Q := by
  unfold kvReadAu kvAu callUpdM
  rcases hrd with hk | ⟨hk, hro, hser⟩
  · rw [if_pos hk]
    iintro #H
    imodintro
    iright
    iexact H
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    unfold txnUpd
    iintro #H
    iright
    iright
    ileft
    isplitr
    · ipureintro; exact ⟨hro, hser⟩
    iexact H

/-- A read's call with no update (`Q` trivial), or a refused transaction's. -/
theorem callUpd_triv (γk : KVNames) (m : InM)
    (h : m.kind = W64 0 ∨
      (m.kind = W64 3 ∧ (txnRefusal (txW m) ≠ none ∨ txn.txnReadonly (txW m) = true))) :
    ⊢ callUpdM (GF := GF) γk m (fun _ => iprop(True)) := by
  unfold callUpdM
  rcases h with hk | ⟨hk, hr | hro⟩
  · rw [if_pos hk]
    imodintro
    ileft
    ipureintro; rfl
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    unfold txnUpd
    ileft
    ipureintro; exact hr
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    unfold txnUpd
    iright
    ileft
    ipureintro; exact ⟨hro, rfl⟩

/-- A transaction the handler's check refuses takes any `Q` (no update fires). -/
theorem callUpd_ref (γk : KVNames) (m : InM) (Q : KVState → IProp GF) (hs : staticRef m) :
    ⊢ callUpdM (GF := GF) γk m Q := by
  unfold callUpdM
  rw [if_neg (by rw [hs.1]; decide), if_neg (by rw [hs.1]; decide), if_neg (by rw [hs.1]; decide)]
  unfold txnUpd
  ileft
  ipureintro; exact hs.2

/-- A read's result is its persistent `Q`. -/
theorem callRes_read (m : InM) (Q : KVState → IProp GF) (σ : KVState)
    (hrd : m.kind = W64 0 ∨
      (m.kind = W64 3 ∧ txn.txnReadonly (txW m) = true ∧ txn.txnServedLocally (txW m) = false)) :
    callResM (GF := GF) m Q σ ⊢ □ Q σ := by
  unfold callResM
  rcases hrd with hk | ⟨hk, hro, hser⟩
  · rw [if_pos hk]
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    unfold txnResAt
    rw [if_pos hro, if_neg (by rw [hser]; decide)]

/-- A write's result is its `Q`. -/
theorem callRes_write (m : InM) (Q : KVState → IProp GF) (σ : KVState) (hg : GenIn m)
    (hk0 : m.kind ≠ W64 0) (h3 : m.kind = W64 3 → txn.txnReadonly (txW m) = false) :
    callResM (GF := GF) m Q σ ⊢ Q σ := by
  unfold callResM
  rw [if_neg hk0]
  rcases genIn_kinds m hg with hk | hk | hk | hk
  · exact absurd hk hk0
  · rw [if_pos (Or.inl hk)]
  · rw [if_pos (Or.inr hk)]
  · rw [if_neg (by rw [hk]; decide)]
    unfold txnResAt
    rw [if_neg (by rw [h3 hk]; decide)]

/-- A refused transaction's call, given `Q` false, cannot have fired an update. -/
theorem callRes_false (m : InM) (σ : KVState) (hs : staticRef m)
    (hser : txn.txnServedLocally (txW m) = false) :
    callResM (GF := GF) m (fun _ => iprop(False)) σ ⊢ False := by
  unfold callResM
  rw [if_neg (by rw [hs.1]; decide), if_neg (by rw [hs.1]; decide)]
  unfold txnResAt
  by_cases hro : txn.txnReadonly (txW m) = true
  · rw [if_pos hro, if_neg (by rw [hser]; decide)]
    iintro #H
    iexact H
  · rw [if_neg hro]

/-- **A call whose prophecy says it fails** (see the file header): the commit made at once (pending
for a write), and the update `call` is given (a pending write's, a no-op's, or none). -/
theorem err_commit (γ : LinkvNames) (γk : KVNames) (i : GoInterface) (m : InM) (hg : GenIn m)
    (hK : ¬ txnKeepW m) (Φ : val → IProp GF) :
    linkvInv (GF := GF) γ γk ∗ linU γ i Φ ⊢
      |={⊤}=> contErr i m Φ ∗ callUpdM γk m (fun _ => iprop(True)) := by
  iintro ⟨#Hinv, HU⟩
  cases hw : isWriteL m
  · imod (errR_commit γ γk i m hw Φ) $$ [HU] with HE
    · iframe Hinv
      iexact HU
    iframe HE
    by_cases hs : staticRef m
    · iapply callUpd_ref γk m _ hs
    rcases genIn_kinds m hg with hk | hk | hk | hk
    · iapply callUpd_triv γk m (Or.inl hk)
    · rw [isWriteL_k1 m hk] at hw; cases hw
    · rw [isWriteL_k2 m hk] at hw; cases hw
    · have hn : txnRefusal (txW m) = none := Classical.byContradiction fun h => hs ⟨hk, h⟩
      by_cases hro : txn.txnReadonly (txW m) = true
      · iapply callUpd_triv γk m (Or.inr ⟨hk, Or.inr hro⟩)
      · have hro' : txn.txnReadonly (txW m) = false := by simpa using hro
        have hpl : txn.txnPlainK (txW m) :=
          Classical.byContradiction fun hp => hK ⟨hk, hn, hro', hp⟩
        have hk0 : m.kind ≠ W64 0 := by rw [hk]; decide
        iapply callUpd_write γk m _ hg hk0 (fun _ => ⟨hro', hpl⟩)
        iapply noop_au γ γk (opOfM m) (opOfM_isKV m) (fun σ hσ hl => by
          rw [opOfM_state m hg hk0 (fun _ => hn) σ hσ hl, mrunL_noWrite_st m hg hk hw hn])
        iexact Hinv
  · imod (errW_commit γ γk i m hg hw Φ) $$ [HU] with ⟨%n, HE, Htok⟩
    · iframe Hinv
      iexact HU
    iframe HE
    by_cases hs : staticRef m
    · iapply callUpd_ref γk m _ hs
    have hk0 : m.kind ≠ W64 0 := fun hk => by rw [isWriteL_k0 m hk] at hw; cases hw
    have hn : m.kind = W64 3 → txnRefusal (txW m) = none :=
      fun hk => Classical.byContradiction fun h => hs ⟨hk, h⟩
    have h3 : m.kind = W64 3 → txn.txnReadonly (txW m) = false ∧ txn.txnPlainK (txW m) := by
      intro hk
      have hro : txn.txnReadonly (txW m) = false := by
        cases hr : txn.txnReadonly (txW m)
        · rfl
        · obtain ⟨hchk, -⟩ := genIn_chk m hg hk
          rw [genIn_readonly_imp m hchk hk hr] at hw; cases hw
      exact ⟨hro, Classical.byContradiction fun hp => hK ⟨hk, hn hk, hro, hp⟩⟩
    iapply callUpd_write γk m _ hg hk0 h3
    iapply write_pend_au γ γk n m (opOfM m) (opOfM_isKV m)
      (fun σ hσ hl => opOfM_state m hg hk0 hn σ hσ hl)
    iframe Hinv Htok

end proofs

end etcd_txnlin
end EtcdGrove
end Perennial
