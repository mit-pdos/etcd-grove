/-
The locked session for a single-member trim. A tracked part of the membership
buckets pays for the deletion and returns idle after the deferred unlock.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Proof.go_etcd_io.bbolt.Read.Ents
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.IDStr
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockOutsideApply

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.schema.Trim

open Iris Iris.BI Iris.ProofMode backend

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Resources exposed to the two traversals and the deferred unlock. -/
def ready (γ : BNames) (P : BParams) (b t : Loc) (id : w64) (v : GoString) (R : IProp GF) :
    IProp GF :=
  iprop(∃ st : BSess, batchLocked γ P b st false ∗ rbPut γ P mvcc.membersBI.name st.S false ∗
    ⌜P.has mvcc.membersBI ∧ P.has mvcc.membersRemovedBI ∧
      P.SB mvcc.membersBI.name = false ∧ P.hk mvcc.membersBI.name (types.idStr id) = false ∧
      bktEnts (bktOf st.S mvcc.membersBI.name) = [(types.idStr id, v)] ∧
      bktEnts (bktOf st.S mvcc.membersRemovedBI.name) = [] ∧
      (bktEnts (bktOf st.C mvcc.membersBI.name)).length ≤ 1 ∧ sint.Z st.pend + 1 < 2 ^ 58⌝ ∗
    (batchLocked γ P b (st.del mvcc.membersBI (types.idStr id) false) false ∗
       rbPut γ P mvcc.membersBI.name (st.del mvcc.membersBI (types.idStr id) false).S false -∗
       ∀ Φ, ▷ (R -∗ Φ #()) -∗
       WP (App (Val (t @!! go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty @!! go!"Unlock")) (Val #())) {{ Φ }}))

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- The read buffer overlays committed values but cannot hide a committed key.
For an idle tracked bucket this bounds the committed tree by the writer's keys. -/
private theorem committed_bound (P : BParams) (st : BSess) (n : GoString) (e : Ent)
    (ht : trkOk P st st.tk) (hf : freeOk P st) (hr : P.RB n = true)
    (hs : bktEnts (bktOf st.S n) = [e]) : (bktEnts (bktOf st.C n)).length ≤ 1 := by
  have h := ht.1 n hr
  rw [hf.2.2.2.2.2 n hr, kOk] at h
  have key : ∀ x ∈ bktEnts (bktOf st.C n), x.1 = e.1 := by
    intro x hx
    have hxc := (bbolt.Ents.mem_bktEnts _ x).1 hx
    rw [← dget_eq_bktOf] at hxc
    have hex : ∃ v, dget st.S n x.1 = some v := by
      rw [← h.2, viewOf, ovB, hxc]
      cases (P.BT.lookup n).bind (fun i => lastVal (bkOf st.R.bks i) x.1) <;> exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hex
    rw [dget_eq_bktOf] at hv
    have hm : (x.1, v) ∈ bktEnts (bktOf st.S n) := (bbolt.Ents.mem_bktEnts _ _).2 hv
    rw [hs, List.mem_singleton] at hm
    simpa using congrArg Prod.fst hm
  have hsort : (bktEnts (bktOf st.C n)).Pairwise (fun a b => go.GoStringLt a.1 b.1) :=
    bbolt.Ents.bktEnts_sorted _
  generalize bktEnts (bktOf st.C n) = es at key hsort ⊢
  match es with
  | [] | [_] => simp
  | a :: b :: es =>
    have hab := (List.pairwise_cons.mp hsort).1 b List.mem_cons_self
    rw [key a List.mem_cons_self, key b (List.mem_cons_of_mem _ List.mem_cons_self)] at hab
    exact absurd hab (go.goStringLt_asymm hab)

private theorem tracked (γ : BNames) (P : BParams) (b : Loc) (st : BSess) :
    batchLocked (GF := GF) γ P b st ⊢ batchLocked γ P b st ∗ ⌜trkOk P st st.tk⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt
  iintro ⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, %n, %w, %u, Hr, Ha, Hm, Hu, Ho, Htrk, Hfk, #Hbr, %Hok⟩, %Hwf⟩
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact ⟨Hok, Hwf⟩
  ipureintro
  exact Hok.2.2.2.2.2.2.2.2.2.2.1

/-- The resulting tracked data. Only the sole member's key is deleted. -/
abbrev after (r : Data) (id : w64) : Data :=
  r.insert mvcc.membersBI.name ((bktOf r mvcc.membersBI.name).delete (types.idStr id))

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- The deleted bucket stays present and empty. Every other bucket is unchanged. -/
theorem after_eq (r : Data) (id : w64) (v : GoString)
    (hmem : bktEnts (bktOf r mvcc.membersBI.name) = [(types.idStr id, v)]) :
    after r id = r.insert mvcc.membersBI.name ∅ := by
  unfold after
  congr 1
  apply GMap.ext
  intro k
  rw [GMap.lookup_empty, GMap.lookup_delete_iff]
  split
  · rfl
  · rename_i h
    cases he : (bktOf r mvcc.membersBI.name).lookup k with
    | none => rfl
    | some x =>
      have hem : (k, x) ∈ bktEnts (bktOf r mvcc.membersBI.name) :=
        (bbolt.Ents.mem_bktEnts _ _).2 he
      simp [hmem] at hem
      exact absurd hem.1.symm h

variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- Prepare both traversals with a single write-back token. The deferred
unlock pays the token and the one-shot update to the lock's client view. -/
theorem wp_lock
    (hLO : batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hUL : batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : Data → IProp GF)
    (b t : Loc) (qo : Qp) (S : GoString → Prop) (r : Data) (id : w64) (v : GoString)
    (hm : P.has mvcc.membersBI) (hmr : P.has mvcc.membersRemovedBI)
    (hRBm : P.RB mvcc.membersBI.name = true) (hRBr : P.RB mvcc.membersRemovedBI.name = true)
    (hHBm : P.HB mvcc.membersBI.name = true) (hSBm : P.SB mvcc.membersBI.name = false)
    (hhk : P.hk mvcc.membersBI.name (types.idStr id) = false)
    (hS : S mvcc.membersBI.name) (hSr : S mvcc.membersRemovedBI.name)
    (hmem : bktEnts (bktOf r mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf r mvcc.membersRemovedBI.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo ∗ wbTok γ ∗
        rbPart γ S r ∗ rbUpdS Pr S r (after r id) }}
      (App (Val (t @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty @!! go!"LockOutsideApply")) (Val #()))
    {{ RET #(); ready γ P b t id v (iprop(bOpen γ qo ∗ rbOwnIn γ S (after r id))) }} := by
  iintro %Φ ⟨#Hpkg, #HB, #Ht, Ho, Hwb, Hrb, HU⟩ HΦ
  icases isBackend_b γ P W Pk b Pr $$ HB with
    ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -, %HPw⟩
  wp_apply (hLO γ P W Pk Pr b t qo) $$ [$Hpkg $HB $Ht $Ho] as
    ⟨%st, Hl, ⟨%Hfree, %-⟩, ⟨HW, HPk, HPr⟩, Ho⟩
  icases tracked γ P b st $$ Hl with ⟨Hl, %Htrk⟩
  icases batchLocked_rbPart γ P b st S r $$ [$Hl $Hrb] with ⟨Hl, Hrb, %Hag⟩
  have hm' : bktEnts (bktOf st.S mvcc.membersBI.name) = [(types.idStr id, v)] := by
    rw [rbAgree_bktOf (P := P) (S := S) (bk := r) Hag hRBm hS]
    exact hmem
  have hr' : bktEnts (bktOf st.S mvcc.membersRemovedBI.name) = [] := by
    rw [rbAgree_bktOf (P := P) (S := S) (bk := r) Hag hRBr hSr]
    exact hrem
  have hlen := committed_bound P st _ _ Htrk Hfree hRBm hm'
  have hlim := HPw.2.2.1
  have hp0 := Hfree.2.1
  icases rbPart_focus γ S r mvcc.membersBI.name hS $$ Hrb with ⟨Hm, Hback⟩
  iapply HΦ
  iunfold ready
  iexists st
  iframe Hl
  isplitl [Hm]
  · rw [rbPut_tracked _ _ _ _ hRBm]
    iapply (rbPart_congr γ (· = mvcc.membersBI.name) (rbData P st.S) r (fun n hn => Hag n (hn.symm ▸ hS))).2 $$ Hm
  isplitr
  · ipureintro; exact ⟨hm, hmr, hSBm, hhk, hm', hr', hlen, by omega⟩
  iintro ⟨Hl, Hm⟩ %Ψ HΨ
  let st1 := st.del mvcc.membersBI (types.idStr id) false
  have hmod := rbAgree_modify (P := P) (S := S) (D := st.S) (bk := r)
    (n := mvcc.membersBI.name) (fun m => m.delete (types.idStr id)) Hag hRBm hS
  ihave Hm : rbPart γ (· = mvcc.membersBI.name) (after r id) $$ [Hm]
  · iapply (rbPart_congr γ (· = mvcc.membersBI.name) (rbData P st1.S) (after r id)
      (fun n hn => hmod.1 n (hn.symm ▸ hS))).1
    rw [← rbPut_tracked (GF := GF) γ P mvcc.membersBI.name _ hRBm]
    iexact Hm
  ihave Hrb := Hback $$ %((bktOf r mvcc.membersBI.name).delete (types.idStr id)) Hm
  have hvs : viewSame P st1 := mvcc.viewSame_del hHBm (viewSame_of_freeOk Hfree)
  have hroom : sint.Z st1.pend + P.hookMax < 2 ^ 58 := by
    have h2 := HPw.2.2.2.1
    have : sint.Z st1.pend = sint.Z st.pend + 1 := by
      show sint.Z (st.pend + W64 1) = _; word
    omega
  ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ P _ hvs
  imod (rbUpdS_spend (P := P) (S := S) (D0 := st.S) (D1 := st1.S) (bk' := after r id)
    Hag hmod.1 hmod.2) $$ [$HU $HPr] with HPr
  wp_apply (batchTxBuffered.Unlock.spec_freeR hUL γ P W Pk Pr b t st1 iprop(True) S (after r id)
    Hfree.2.2.2.2.1 hroom) $$ [$Hpkg $HB $Ht $Hl $Hwb $Hrb HW HPk HPr] as ⟨-, Hrb⟩
  · ileft; iframe HW HPk Hth HPr; ipureintro; exact Hnw
  iapply HΨ
  iframe Ho Hrb

/-- The standard store tracks both buckets. The members bucket is outside
the MVCC key range and the member key is outside the commit hook's domain. -/
theorem wp_lock_real
    (hLO : batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hUL : batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : Data → IProp GF)
    (t : Loc) (qo : Qp) (S : GoString → Prop) (r : Data) (id : w64) (v : GoString)
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI)
    (hS : S mvcc.membersBI.name) (hSr : S mvcc.membersRemovedBI.name)
    (hmem : bktEnts (bktOf r mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf r mvcc.membersRemovedBI.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackend d.γB d.P W Pk d.be Pr ∗ bF go!"batchTx" d.be ↦□ t ∗ bOpen d.γB qo ∗ wbTok d.γB ∗
        rbPart d.γB S r ∗ rbUpdS Pr S r (after r id) }}
      (App (Val (t @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty @!! go!"LockOutsideApply")) (Val #()))
    {{ RET #(); ready d.γB d.P d.be t id v (iprop(bOpen d.γB qo ∗ rbOwnIn d.γB S (after r id))) }} :=
  wp_lock hLO hUL d.γB d.P W Pk Pr d.be t qo S r id v hm hmr
    (kb_RB d _ (by decide)) (kb_RB d _ (by decide))
    (kb_HB d _ (by decide)) (kb_SB d _ (by decide)) (kb_hk d _ _ (by decide)) hS hSr hmem hrem

/-- A standalone backend needs no external update for the lock's client view. -/
theorem wp_lock_standalone
    (hLO : batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hUL : batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (d : mvcc.KBReal) (W Pk : IProp GF)
    (t : Loc) (qo : Qp) (S : GoString → Prop) (r : Data) (id : w64) (v : GoString)
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI)
    (hS : S mvcc.membersBI.name) (hSr : S mvcc.membersRemovedBI.name)
    (hmem : bktEnts (bktOf r mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf r mvcc.membersRemovedBI.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackend d.γB d.P W Pk d.be ∗ bF go!"batchTx" d.be ↦□ t ∗ bOpen d.γB qo ∗ wbTok d.γB ∗
        rbPart d.γB S r }}
      (App (Val (t @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty @!! go!"LockOutsideApply")) (Val #()))
    {{ RET #(); ready d.γB d.P d.be t id v
        (iprop(bOpen d.γB qo ∗ rbOwnIn d.γB S (r.insert mvcc.membersBI.name ∅))) }} := by
  rw [← after_eq r id v hmem]
  iintro %Φ ⟨#Hpkg, #HB, #Ht, Ho, Hwb, Hrb⟩ HΦ
  ihave HU := rbUpdS_true (GF := GF) S r (after r id)
  iapply (wp_lock_real hLO hUL d W Pk (fun _ => iprop(True)) t qo S r id v hm hmr hS hSr hmem hrem)
    $$ %Φ [$Hpkg $HB $Ht $Ho $Hwb $Hrb $HU] HΦ

end Perennial.EtcdGrove.schema.Trim
