/- The crash writer for an auth session, including single and multi-write examples. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterEntryCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MergedImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealSession
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- The exact write performed by UnsafeSaveAuthEnabled preserves the revision,
the users with their credentials and the roles with their permissions. -/
theorem authBucketsAt_enable {st : auth.AuthState} {v : backend.Data} (ha : authBucketsAt st v) :
    authBucketsAt {st with enabled := true}
      (authReal.rbWr v (authReal.authWrRb (.saveEnabled true))) := by
  obtain ⟨⟨⟨hU, hR, hw⟩, -, hr, hu, hur, hl, hlr⟩, hb⟩ := ha
  have hn : schema.authEnabledKey ≠ schema.authRevisionKey := by decide
  simp only [authBucketsAt, schema.authBucketsAre, schema.authWf, schema.enabledOf, authDataOf,
    authReal.rbWr, authReal.authWrRb, authReal.authBI_name, GMap.lookup_insert, ↓reduceIte,
    GMap.lookup_insert_ne _ _ (by decide : go!"auth" ≠ go!"authUsers"),
    GMap.lookup_insert_ne _ _ (by decide : go!"auth" ≠ go!"authRoles"),
    GMap.lookup_insert_ne _ _ hn, Option.getD_some]
  refine ⟨⟨⟨hU, hR, ?_⟩, ?_, hr, hu, hur, hl, hlr⟩, hb⟩
  · intro x hx; rw [GMap.lookup_insert_ne _ _ hn] at hx; exact hw x hx
  · decide

/-- The only mutable component of the rest image in an admin entry is auth. -/
theorem ilModel_admin (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.adminKindOk rq)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index) :
    ilModel γr k0 (A ++ [m]) = ((ilModel γr k0 A).1, (ilModel γr k0 A).2.1,
      adminNext rq (ilModel γr k0 A).2.2) := by
  obtain ⟨hn, hm⟩ := adminKindOk_noCluster rq hk
  simp only [ilModel, srvImgModelOn, ← List.append_assoc,
    kvLeasesOn_snoc_admin _ _ m rq ht hd hdec hv ha, restModelAt_append,
    restEntry_normal _ m rq _ ht hd hdec, apply.restAfter_other rq _ _ hn hm
      (fun h => by unfold apply.adminKindOk at hk; rw [h] at hk; exact hk),
    kvRaftOfOn_snoc, kvEntryOn_admin _ _ _ m rq ht hd hdec hv ha]

/-- The successful branch at UnsafeSaveAuthEnabled. The root check fixes the
unique successor without assuming a deterministic result for unrelated requests. -/
theorem ilModel_authEnable (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.dispatchKind rq = .authEnable)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hs : let st := (ilModel γr k0 A).2.2
          auth.authEnableF st.enabled st = .next {st with enabled := true}) :
    ilModel γr k0 (A ++ [m]) = ((ilModel γr k0 A).1, (ilModel γr k0 A).2.1,
      {(ilModel γr k0 A).2.2 with enabled := true}) := by
  rw [ilModel_admin γr k0 A m rq ht hd hdec (by simp [apply.adminKindOk, hk]) (by rw [hk]; rfl) hv]
  let st := (ilModel γr k0 A).2.2
  change auth.authEnableF st.enabled st = .next {st with enabled := true} at hs
  have he : st.enabled = false := by
    cases h : st.enabled
    · rfl
    · simp [auth.authEnableF, h] at hs
  have ha : auth.adminOk st (some (auth.authInfoM (apply.principalOf rq))) := by
    simp [auth.adminOk, he]
  have heq (x : auth.AuthState) : adminStateR rq st x ↔ x = {st with enabled := true} := by
    simp [adminStateR, ha, hk, authRelState, auth.stepOf, hs, outState]
  have hr := (heq _).2 rfl
  have hdet : authDet rq st := ⟨_, hr, fun x hx => (heq x).1 hx⟩
  rw [adminNext_of_det _ _ _ hdet hr]

/-- RoleAdd writes the role before commitRevision writes the revision. Between
those two writes the view represents neither endpoint of the entry. -/
theorem roleAdd_pending {st : auth.AuthState} {v : backend.Data} (name : GoString)
    (hnew : st.roles.lookup name = none) (ha : authBucketsAt st v) :
    let v' := authReal.rbWr v (authReal.authWrRb (.putRole name ⟨name, []⟩))
    ¬ authBucketsAt st v' ∧ ¬ authBucketsAt (auth.bump (auth.putRole st name [])) v' := by
  intro v'
  constructor
  · intro h
    have he := h.1.2.2.2.2.2.1 name
    simp [v', authReal.rbWr, authReal.authWrRb, authReal.authRolesBI_name, authDataOf, hnew] at he
  · intro h
    have hr := (authReal.bucketsAt_viewAt ha).1.2.1
    have hr' := (authReal.bucketsAt_viewAt h).1.2.1
    simp only [v', authReal.rbWr, authReal.authWrRb, authReal.authRolesBI_name,
      backend.bktOf, GMap.lookup_insert_ne _ _ (by decide : go!"authRoles" ≠ go!"auth"),
      auth.bump, auth.putRole] at hr' hr
    omega

/-- Both writes of a role creation as one lock session, with precisely
the revision equation of commitRevision in the on mode. -/
theorem authBucketsAt_roleAdd {st : auth.AuthState} {v : backend.Data}
    (name : GoString) (x : w64) (hx : uint.nat x = st.revision + 1)
    (hle : (auth.roleEncode ⟨name, []⟩).length ≤ bbolt.bboltEntryMax) (ha : authBucketsAt st v) :
    let v' := authReal.rbWr v (authReal.authWrRb (.putRole name ⟨name, []⟩))
    authBucketsAt (auth.bump (auth.putRole st name []))
      (authReal.rbWr v' (authReal.authWrRb (.saveRev x))) := by
  intro v'
  obtain ⟨hat, hu, ⟨dR, hr⟩⟩ := authReal.bucketsAt_viewAt ha
  have hr' := authReal.rolesAt_put (st := st) ⟨name, []⟩ [] hr ⟨rfl, .nil⟩ hle
  have hat' := authReal.authAt_revision (st := st) x hat
  rw [hx] at hat'
  apply authReal.viewAt_bucketsAre
  · simp only [v', authDataOf, authReal.rbWr, authReal.authWrRb, authReal.authBI_name,
      authReal.authRolesBI_name, GMap.lookup_insert, Option.getD_some,
      GMap.lookup_insert_ne _ _ (by decide : go!"authRoles" ≠ go!"auth"),
      GMap.lookup_insert_ne _ _ (by decide : go!"authRoles" ≠ go!"authUsers"),
      GMap.lookup_insert_ne _ _ (by decide : go!"auth" ≠ go!"authUsers"),
      GMap.lookup_insert_ne _ _ (by decide : go!"auth" ≠ go!"authRoles")]
    exact ⟨hat', hu, _, hr'⟩
  · exact Nat.succ_pos _

/-- At unlock the store supplies the final auth view. The other buckets
still describe the same lease table and the same cluster metadata. -/
theorem restImgI_admin {γr : ReadNames} {k0 : Nat} {A B : List EntryModel} {v v' : backend.Data}
    {st : auth.AuthState}
    (hstep : ilModel γr k0 B = ((ilModel γr k0 A).1, (ilModel γr k0 A).2.1, st))
    (hoff : ∀ n, ¬ auth.authBkts n → v'.lookup n = v.lookup n)
    (ha : authBucketsAt st v') (h : restImgI γr k0 A v) :
    restImgI γr k0 B v' := by
  simp only [ilModel, Prod.mk.injEq] at hstep
  obtain ⟨h1, h2, h3⟩ := hstep
  obtain ⟨⟨f, hf, hD⟩, -⟩ := h
  refine ⟨⟨f, h1.symm ▸ hf, fun n hn hna => ?_⟩, ?_⟩
  · rw [hoff n hna, hD n hn hna, h1, restLeasesWith_bk_congrIL f _ _ _ h2]
  · rw [h3]; exact ha

namespace etcd_dist.Skel
open go_etcd_io.etcd.server.v3.etcdserver.cindex
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Close one admin entry at the end of its batch-lock session, regardless
of the number of physical writes. Only the final auth buckets have to match
the committed successor. The hook and apply thread discharge the index update. -/
theorem writerAdminCr_closeOpt (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.adminKindOk rq)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hTM : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (W : WriterPr GF := .ordinary) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
      authReal.sessionClose (batchLockInv γ TM)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
          ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
        iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
          applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
        (W.P γr k0 γ.ph.ls) (kvAuth γr.kv (A ++ [m])) := by
  simp only [applyThreadOpt_eq_Q]
  iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
  iunfold authReal.sessionClose
  isplitr
  · ipureintro; exact srvAuthAtLog_rev_pos _ _
  iintro %v0 %v1 %hfinal %hoff ⟨Hhd, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩ Hpr
  by_cases hn : A = []
  · subst A
    ihave %hf := srv_first_boot γr.raft ([] ++ [m]) m rfl $$ [$Hlog $Hlb]
    have := hf.1
    rw [ht] at this
    exact absurd this (by decide)
  have hstep := ilModel_admin γr k0 A m rq ht hd hdec hk ha hv
  have hend : kvAuth γr.kv (A ++ [m]) = adminNext rq (ilModel γr k0 A).2.2 := by
    rw [kvAuth_unmasked]
    exact congrArg (fun x => x.2.2) hstep
  rw [hend] at hfinal
  have hw : restImg γr k0 (A ++ [m]).dropLast v0 → restImg γr k0 (A ++ [m]) v1 := by
    rw [List.dropLast_concat]
    rintro (h | ⟨he, -⟩)
    · exact Or.inl (restImgI_admin hstep hoff hfinal h)
    · exact (hn he).elim
  have hw' : restImg γr k0 (A ++ [m]) v0 → restImg γr k0 (A ++ [m]) v1 := by
    rintro (h | ⟨he, -⟩)
    · exact Or.inl (restImgI_admin (A := A ++ [m]) (by rw [hstep]) hoff hfinal h)
    · simp at he
  have hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := by
    unfold kvModel
    rw [kvFold_snoc _ _ _ (not_revokeSkipped_of_dec hdec (adminKindOk_nonRevoke rq hk))
      (capEntry_of_nonwrite _ _ hdec (not_writeKind_of_admin ha)), kvEntryOn_admin _ _ _ m rq ht hd hdec hv ha]
  have hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A := by
    rw [crevOf_snoc]; unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hd, hdec]
    exact apply.dispatchCrev_nonCmp _ _ _ _ (fun e => by rw [e] at ha; contradiction)
  have hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by
      rw [hdec] at hd'; cases hd'; exact adminKindOk_nonPrimary rq hk)
  have hi : uint.Z m.index = uint.Z st.p + 1 := by
    have h1 := hpre.2.1; have h2 := hpre.2.2.1; rw [h1] at h2 ⊢; word
  have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z st.p + 1 := by simp; omega
  let s := { st with k := m.index, pending := true }
  let q := qo.getD (1 : Qp).half
  have hB : srvLatePub γw γr E ∗ (crLink γr γw k0 γil).B ⊢ (False : IProp GF) := by
    simp only [crLink, writerLink, writeLink, revisionLink]
    iintro ⟨#Hb, ⟨HB, -⟩⟩
    iunfold srvLatePub at Hb
    icases Hb with ⟨%nm, #Hb, -⟩
    iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hb $HB]
  ihave Hpr := W.forget γr k0 γ.ph.ls v0 $$ Hpr
  ihave #Hlink := Hinv
  isimp only [crLink] at Hlink
  imod (srvPr_write_ofQ (Rw := TRow.triv) q γ (writeLink (revisionLink γr γw)) γr k0 γil _ hB
    s rfl (A ++ [m]) hc v0 v1 hw hw') $$ [$Hlink $Hp $Hlog $Hlb $Hst $Hpr] with
    ⟨Hst, Hpr, -, #Hn, -⟩
  ihave Hpr := W.restore γr k0 γ.ph.ls A m v1 $$ [$Hn $Hpr]
  iunfold hookDone at Hhd
  icases Hhd with ⟨%mm, Hmt, HTM, #Hreg⟩
  icases hTM mm $$ HTM with ⟨Hbw, Hback⟩
  imod (crCloseIdQ q γ s γr γw E k0 γil A m rfl hi hlen.symm hid hcl hrev)
    $$ Hinv Hp Hlb Hn Hu Hbw Hst with ⟨Hst, Htok, Hu, Hbw⟩
  ihave HTM := Hback $$ Hbw
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu Hpr
  iunfold batchLockInv
  iexists mm
  iframe
  iexact Hreg

end etcd_dist.Skel
end Perennial.EtcdGrove
