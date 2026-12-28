/-
**A proposal's update at the deployment's auth setting `false`, over the one KV invariant** (no-mode N3
m5a, 2026-12-06): `kv_prop_au`'s, over the merged `kvInv` (`KVAuthModel`), for the proposals of the
off permits (`reqPropOk`: plain requests, a compaction, a grant or a revocation). At `γk.au = false`
the invariant keeps no admin entry committed above `c0` (`noAdminAbove`, the m5a amendment), so no
`AuthEnable` (`noAuthEnable`), the fold's auth state is disabled and every request granted
(`grantedAt_of_noAE`); the off permits propose no admin request, so the appended entry keeps it
(`kvInvOn_facts_snoc`'s `hae`): that fact is preserved here, not assumed.
A client's update (`kvOpAu`, `kvOpAu1`) fires at the model's whole state `kvModelSt`, leases included
(#90, ported from `lease-kvswitch`, 2026-12-08: until then it refuted a granting cluster through the share
invariant); a client's grant or revocation fires its update and steps the leases' deposits (`kvDepInv`),
and the server's expiry revocation fires the lease's deposit.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- A request of a kind the verified proposers send is no `AuthEnable`. -/
theorem putgetKind_ne_authEnable (k : apply.ReqKind) (h : putgetKind k) : k ≠ .authEnable := by
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

/-- A request of a kind the verified proposers send is no admin step. -/
theorem putgetKind_noAdmin (k : apply.ReqKind) (h : putgetKind k) : adminDispatchKind k = false := by
  rcases h with h | h | h | h | h <;> rw [h] <;> rfl

/-- ... and no auth query. -/
theorem putgetKind_noAuth (k : apply.ReqKind) (h : putgetKind k) : authOffKind k = false := by
  rcases h with h | h | h | h | h <;> rw [h] <;> rfl

/-- **With no `AuthEnable` committed, every request is granted** (the fold's auth state disabled,
`kvFold_off`). -/
theorem grantedAt_of_noAE (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel)
    (h : noAuthEnable γk.c0 L) : grantedAt γk rq L :=
  kvGrantedL_of_disabled _ _ rq (kvFold_off γk L h).1

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The workload facts, one entry on, from the pin** (`kvWorkOn_snoc` at the cluster's pinned
workload `wl`: the entry within it). -/
theorem kvWorkOn_snoc_pin (cfg : SrvRaft) (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hs : entryShapeOn γk.lm e) (hc : e.typ ≠ W32 0 → ccPolOk cfg e.data) (hk : entryPutsOk e)
    (ha : attrEntryOk cfg.cfg e) (wl : Option KVWl) (hw : ∀ w, wl = some w → entryInW w e) :
    ⊢ kvWork (GF := GF) cfg γk L -∗ entryClaim γk.ids e -∗ entryLead cfg.cl e -∗ kvWlIs γk wl -∗
      kvWork cfg γk (L ++ [e]) := by
  iintro Hw #He #Hel #Hpin'
  iunfold kvWork at Hw
  icases Hw with ⟨%Hsh, ⟨#Hcl, #Hls⟩, %wl', #Hpin, %Hwl⟩
  ihave %Heq := kvWlIs_agree γk wl wl' $$ Hpin' Hpin
  subst Heq
  iunfold kvWork
  isplitr
  · ipureintro
    obtain ⟨hs0, hc0, hk0, hl0, ha0⟩ := Hsh
    refine ⟨fun m hm => ?_, fun m hm => ?_, logPutsOk_snoc L e hk0 hk, hl0,
      (attrLogOk_append _ _ _).2 ⟨ha0, fun m hm => by rw [List.mem_singleton] at hm; subst hm; exact ha⟩⟩
    · rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hs0 m hm
      · subst hm; exact hs
    · rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hc0 m hm
      · subst hm; exact hc
  isplitr
  · isplitr
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hcl He
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hls Hel
  iexists wl
  iframe Hpin
  ipureintro
  exact ⟨kvWlOk_snoc Hwl.1 hw, Hwl.2⟩

/-- **The one invariant's lease slot after an entry that keeps the deposits' ids, auth off** (`kvGrantDep_snoc`'s;
#90, ported from `lease-kvswitch`). -/
theorem kvGrantDepM_snoc_off (γk : KVNames) (hau : γk.au = false) (L : List EntryModel) (e : EntryModel)
    (d : List w8) (rq : apply.IRRModel) (het : e.typ = W32 0) (hed : e.data = d)
    (hdec : apply.irrDecode d = some rq)
    (hdep : depIds γk (kvModelSt γk (L ++ [e])) = depIds γk (kvModelSt γk L)) :
    ⊢ kvGrantDepM (GF := GF) γk L -∗ grantIdOwn γk rq -∗ kvGrantDepM γk (L ++ [e]) := by
  iintro HG Hgo
  ihave HG := (kvGrantDepM_off γk L hau).1 $$ HG
  ihave HG := kvGrantDep_snoc γk L e d rq het hed hdec hdep $$ HG Hgo
  iapply (kvGrantDepM_off γk (L ++ [e]) hau).2 $$ HG

/-- **A write proposal's update at `au = false`** (`kv_prop_auW`'s, over the merged `kvInv`). -/
theorem kv_prop_auW_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) (hd : d ≠ []) (hdec : apply.irrDecode d = some rq)
    (hk : reqDataOk d rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE : ↑kvN ⊆ E) (hau : γk.au = false) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗ reqPropOkW γk rq Qr ={E}=∗
      srvPropAu1 γ d Qr := by
  have Hdisj := kvN_raftN
  iintro #Hinv #Hcl #Hreg Hok
  have hsh : ∀ e : EntryModel, e.typ = W32 0 → e.data = d → rqShape γk.lm rq →
      entryShapeOn γk.lm e := by
    intro e het hed hs
    exact ⟨fun _ => Or.inr ⟨rq, by rw [hed]; exact hdec, ⟨id, hid⟩, Or.inl hs⟩, fun h => absurd het h⟩
  ihave #Hecl : iprop(∀ e : EntryModel, ⌜e.data = d⌝ -∗ entryClaim γk.ids e) $$ []
  · iintro %e %hed
    iunfold entryClaim
    iright
    iexists rq, id, γf, γk.ids.key
    rw [hed]
    iunfold idClaim at Hcl
    iframe Hcl Hreg
    ipureintro; exact ⟨hdec, hid⟩
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM' := kvMainN_sub_of kvN_raftN
  -- the appended entry is no `AuthEnable` (the off permits propose plain or leased requests)
  have hae : ∀ (e : EntryModel), e.data = d → putgetKind (apply.dispatchKind rq) → γk.au = false → ∀ rq',
      apply.irrDecode e.data = some rq' → authOffKind (apply.dispatchKind rq') = false :=
    fun e hed hp _ rq' h' => by
      rw [hed, hdec] at h'; cases h'; exact putgetKind_noAuth _ hp
  iunfold reqPropOkW at Hok
  icases Hok with (%Hno | ⟨%op, %Q, %Hop, ⟨%wl, #Hpin, %Hwl⟩, #Hau⟩ | ⟨%op, %Q, %γc, %Hop, ⟨%wl, #Hpin, %Hwl⟩, Hau⟩)
  · -- no KV write
    obtain ⟨hplain, hnw, hshape, hQr⟩ := Hno
    subst hQr
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iinv Hinv with >Hi Hclose
    all_goals try exact HkvM'
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists L
    iframe HL
    isplit
    · iintro HL
      imod Hmask with -
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
      imodintro
      itrivial
    · iintro %e ⟨%He, HL⟩
      imod Hmask with -
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
      have hent : kvModel γk (L ++ [e]) = kvModel γk L :=
        kvModelOn_snoc_nonwrite γk L e rq (by rw [hed]; exact hdec) (plainReq_noAdminP rq hplain) hnw
      have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L :=
        kvLeasesOn_snoc_nonwrite γk L e rq (by rw [hed]; exact hdec) (plainReq_noAdminP rq hplain) hnw
      ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (fun hk => by
        have h := hplain.2; rw [hk] at h; simp [putgetKind] at h)
      ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
      ihave #Hw' := kvWorkOn_snoc γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        (Or.inr fun w => entryInW_of_data w e d rq hed hdec (reqInW_of_nonwrite w rq hnw))
        $$ Hw (Hecl $$ %e %hed)
        HentryLead
      ihave HG := kvGrantDepM_snoc_keep γk L e (entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
        rw [hed, hdec] at h'; cases h'
        exact plainReqL_nonGrant _ _ (plainReqL_of_plainReq γk.lm _ hplain)))
        (by unfold kvModelSt; rw [hent, hentL]) $$ HG
      imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (putgetKind_notAlarm hplain.2))) $$ Heo with Heo
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext
        iexists L ++ [e]
        rw [hent, hentL, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec)
          (plainReq_noAdminP rq hplain)]
        iframe HL Hσ Hh Hw' HG Heo
        ipureintro
        exact kvInvOn_facts_snoc γ γk L e Hok hidx'
          (commitOkOn_plain _ _ _ _ L e d rq hed hdec hplain)
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainReq_nonCmp _ hplain)) (by omega)
          (hae e hed hplain.2)
      imodintro
      iintro !>
      itrivial
  · -- a plain write, with its client's update (persistent, or fired at most once)
    obtain ⟨hplain, hop, hshape, hQr⟩ := Hop
    subst hQr
    have hna := (plainReqL_facts _ rq hplain).2.1
    iunfold kvOpAu at Hau
    iunfold kvAu at Hau
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iinv Hinv with >Hi Hclose
    all_goals try exact HkvM'
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
    imod (fupd_mask_subseteq (kvN_diff_main (⊤ \ ↑srvRaftN))) with Hsb
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    imodintro
    iexists L
    iframe HL
    isplit
    · iintro HL
      icases Hucl with ⟨Habort, -⟩
      imod Habort $$ [Hc] with Hau
      · iunfold etcdKV; iexact Hc
      imod Hsb with -
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
      imodintro
      itrivial
    · iintro %e ⟨%He, HL⟩
      by_cases hcap : cappedAt γk rq L
      · -- (#89 step 3 P3) capped at the commit: the capped applier refuses it (`ErrNoSpace`), the client's
        -- update put back unfired, the state kept
        icases Hucl with ⟨Habort, -⟩
        imod Habort $$ [Hc] with -
        · iunfold etcdKV; iexact Hc
        obtain ⟨het, hed, hidx, hsz⟩ := He
        have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
        have hdata : e.data ≠ [] := by rw [hed]; exact hd
        have hidxe : uint.Z γk.c0 < uint.Z e.index := by
          have := Hok.2.2.2.1
          omega
        have hcE := capEntry_of_cappedAt γk rq L e het hdata hidxe (by rw [hed]; exact hdec) hcap
        have hent : kvModel γk (L ++ [e]) = kvModel γk L := kvModel_snoc_capped γk L e hcE
        have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L := kvLeases_snoc_capped γk L e hcE
        ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (fun hk => by
          have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
        ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
        ihave #Hw' := kvWorkOn_snoc_pin γ.raft γk L e (hsh e het hed hshape)
          (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
          wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed) HentryLead Hpin
        ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk rq (fun hk => by
          have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
        ihave HG := kvGrantDepM_snoc_off γk hau L e d rq het hed hdec (by
          show depIds γk (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) = depIds γk (kvModelSt γk L)
          rw [hent, hentL]; rfl) $$ HG Hgo
        imod Hsb with -
        imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (reqKVOp_notAlarm hop))) $$ Heo with Heo
        imod Hclose $$ [HL Hσ Hh HG Heo] with -
        · inext
          iexists L ++ [e]
          rw [hent, hentL, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
          iframe HL Hσ Hh Hw' HG Heo
          ipureintro
          exact kvInvOn_facts_snoc γ γk L e Hok hidx'
            (commitOkOn_L _ _ _ _ L e d rq hed hdec (Or.inl hplain))
            (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainReqL_nonCmp _ _ hplain)) (by omega)
            (hae e hed (plainReqL_facts _ rq hplain).2.2)
        imodintro
        iintro !>
        ileft
        ipureintro; exact hcap
      icases Hucl with ⟨-, Hcommit⟩
      isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
      have hnae : noAuthEnable γk.c0 L := noAuthEnable_of_noAdminAbove _ L (Hok.2.2.2.2.2.2.2.2.2 hau)
      imod ghostVar_update_halves (kvOpStep op σ) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
      imod Hcommit $$ [Hc] with #HQ
      · iunfold etcdKV; isplitl [Hc]
        · iexact Hc
        · ipureintro; rw [← Hag]; exact kvRoom_modelOn γk L Hok.2.2.2.2.2.2.2.1
      have hdata : e.data ≠ [] := by rw [hed]; exact hd
      have hidxe : uint.Z γk.c0 < uint.Z e.index := by
        have := Hok.2.2.2.1
        omega
      have hst : kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvOpStep op σ := by
        rw [kvModelOn_snoc_granted γk L e rq Hok.2.2.2.2.1 Hok.2.2.2.2.2.1.1 het hdata
          (by rw [hed]; exact hdec) hidxe hna (fun _ => grantedAt_of_noAE γk rq L hnae)
          (not_revokeSkipped_of_dec (by rw [hed]; exact hdec)
            (fun h => by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h))
            (capEntry_of_not_cappedAt γk rq L e (by rw [hed]; exact hdec) hcap), Hag]
        unfold kvReqStep; rw [hop]
      ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (fun hk => by
        have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
      ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
      ihave #Hw' := kvWorkOn_snoc_pin γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed)
        HentryLead Hpin
      ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk rq (fun hk => by
        have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
      ihave HG := kvGrantDepM_snoc_off γk hau L e d rq het hed hdec (by
        show depIds γk (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) = depIds γk (kvModelSt γk L)
        rw [hst, ← Hag]
        exact depIds_isKV γk op (reqKVOp_opIsKV hop
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)) _) $$ HG Hgo
      imod Hsb with -
      imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (reqKVOp_notAlarm hop))) $$ Heo with Heo
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext
        iexists L ++ [e]
        rw [hst, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
        iframe HL Hσ Hh Hw' HG Heo
        ipureintro
        exact kvInvOn_facts_snoc γ γk L e Hok hidx'
          (commitOkOn_L _ _ _ _ L e d rq hed hdec (Or.inl hplain))
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainReqL_nonCmp _ _ hplain)) (by omega)
          (hae e hed (plainReqL_facts _ rq hplain).2.2)
      have hσ : kvModelSt γk L = σ := Hag
      imodintro
      iintro !>
      iright
      rw [hσ]
      iexact HQ

  · -- a plain write, with its client's update (persistent, or fired at most once)
    obtain ⟨hplain, hop, hshape, hQr⟩ := Hop
    subst hQr
    have hna := (plainReqL_facts _ rq hplain).2.1
    iunfold kvOpAu1S at Hau
    iunfold kvAu1G at Hau
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iinv Hinv with >Hi Hclose
    all_goals try exact HkvM'
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
    imod (fupd_mask_subseteq (kvN_diff_main (⊤ \ ↑srvRaftN))) with Hsb
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    imodintro
    iexists L
    iframe HL
    isplit
    · iintro HL
      icases Hucl with ⟨Habort, -⟩
      imod Habort $$ [Hc] with Hau
      · iunfold etcdKV; iexact Hc
      imod Hsb with -
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
      imodintro
      iexact Hau
    · iintro %e ⟨%He, HL⟩
      by_cases hcap : cappedAt γk rq L
      · -- (#89 step 3 P3) capped at the commit: the capped applier refuses it (`ErrNoSpace`), the client's
        -- update put back unfired, the state kept
        icases Hucl with ⟨Habort, -⟩
        imod Habort $$ [Hc] with -
        · iunfold etcdKV; iexact Hc
        obtain ⟨het, hed, hidx, hsz⟩ := He
        have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
        have hdata : e.data ≠ [] := by rw [hed]; exact hd
        have hidxe : uint.Z γk.c0 < uint.Z e.index := by
          have := Hok.2.2.2.1
          omega
        have hcE := capEntry_of_cappedAt γk rq L e het hdata hidxe (by rw [hed]; exact hdec) hcap
        have hent : kvModel γk (L ++ [e]) = kvModel γk L := kvModel_snoc_capped γk L e hcE
        have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L := kvLeases_snoc_capped γk L e hcE
        ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (fun hk => by
          have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
        ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
        ihave #Hw' := kvWorkOn_snoc_pin γ.raft γk L e (hsh e het hed hshape)
          (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
          wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed) HentryLead Hpin
        ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk rq (fun hk => by
          have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
        ihave HG := kvGrantDepM_snoc_off γk hau L e d rq het hed hdec (by
          show depIds γk (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) = depIds γk (kvModelSt γk L)
          rw [hent, hentL]; rfl) $$ HG Hgo
        imod Hsb with -
        imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (reqKVOp_notAlarm hop))) $$ Heo with Heo
        imod Hclose $$ [HL Hσ Hh HG Heo] with -
        · inext
          iexists L ++ [e]
          rw [hent, hentL, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
          iframe HL Hσ Hh Hw' HG Heo
          ipureintro
          exact kvInvOn_facts_snoc γ γk L e Hok hidx'
            (commitOkOn_L _ _ _ _ L e d rq hed hdec (Or.inl hplain))
            (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainReqL_nonCmp _ _ hplain)) (by omega)
            (hae e hed (plainReqL_facts _ rq hplain).2.2)
        imodintro
        iintro !>
        ileft
        ipureintro; exact hcap
      icases Hucl with ⟨-, Hcommit⟩
      isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
      have hnae : noAuthEnable γk.c0 L := noAuthEnable_of_noAdminAbove _ L (Hok.2.2.2.2.2.2.2.2.2 hau)
      imod ghostVar_update_halves (kvOpStep op σ) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
      have hdata : e.data ≠ [] := by rw [hed]; exact hd
      have hidxe : uint.Z γk.c0 < uint.Z e.index := by
        have := Hok.2.2.2.1
        omega
      have hst : kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvOpStep op σ := by
        rw [kvModelOn_snoc_granted γk L e rq Hok.2.2.2.2.1 Hok.2.2.2.2.2.1.1 het hdata
          (by rw [hed]; exact hdec) hidxe hna (fun _ => grantedAt_of_noAE γk rq L hnae)
          (not_revokeSkipped_of_dec (by rw [hed]; exact hdec)
            (fun h => by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h))
            (capEntry_of_not_cappedAt γk rq L e (by rw [hed]; exact hdec) hcap), Hag]
        unfold kvReqStep; rw [hop]
      -- (#102 item 16) told that no `NOSPACE` alarm was on: the entry was not capped
      ihave #Hrl : monoListLbOwn γk.rlog (L ++ [e]) $$ [HL]
      · rw [Hok.2.2.2.2.2.2.1]
        iunfold srvRLog at HL
        iapply (monoListLbOwn_get γ.raft.log _ (L ++ [e])) $$ HL
      ihave #Hdl : disarmLogOk γk L $$ [Heo]
      · icases Heo with ⟨-, -, #Hdl⟩; iexact Hdl
      imod Hcommit $$ [Hc] with HQ
      · iunfold etcdKV; isplitl [Hc]
        · iexact Hc
        isplitr
        · ipureintro; rw [← Hag]; exact kvRoom_modelOn γk L Hok.2.2.2.2.2.2.2.1
        have hs1 : kvModelSt γk (L ++ [e]) = kvOpStep op (kvModelSt γk L) := by
          show kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = _
          rw [hst, ← Hag]; rfl
        rw [← Hag, show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]
        iapply (spaceOffAt_of_commit γk rq op L e hop
          (irrDecode_rqTxnFits hdec (by have := hk.1; omega)) hcap hs1) $$ Hrl Hdl
      ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (fun hk => by
        have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
      ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
      ihave #Hw' := kvWorkOn_snoc_pin γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed)
        HentryLead Hpin
      ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk rq (fun hk => by
        have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
      ihave HG := kvGrantDepM_snoc_off γk hau L e d rq het hed hdec (by
        show depIds γk (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) = depIds γk (kvModelSt γk L)
        rw [hst, ← Hag]
        exact depIds_isKV γk op (reqKVOp_opIsKV hop
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)) _) $$ HG Hgo
      imod Hsb with -
      imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (reqKVOp_notAlarm hop))) $$ Heo with Heo
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext
        iexists L ++ [e]
        rw [hst, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
        iframe HL Hσ Hh Hw' HG Heo
        ipureintro
        exact kvInvOn_facts_snoc γ γk L e Hok hidx'
          (commitOkOn_L _ _ _ _ L e d rq hed hdec (Or.inl hplain))
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainReqL_nonCmp _ _ hplain)) (by omega)
          (hae e hed (plainReqL_facts _ rq hplain).2.2)
      have hσ : kvModelSt γk L = σ := Hag
      imod kvRes_alloc γc Q σ _ $$ HQ with #HQ
      imodintro
      iintro !>
      iright
      rw [hσ]
      iexact HQ

/-- A skipped or refused revocation, or one of an absent lease, leaves the model unchanged.
Only an accepted revocation of a live lease changes the model. This also covers expiry under
auth when the root credential is out of date by the time the entry commits. -/
theorem kvModelStOn_snoc_revoke (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (rq : apply.IRRModel) (hch : γk.ch0 = apply.alarmChain true false false)
    (h0 : γk.log0 ≠ []) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hidx : uint.Z γk.c0 < uint.Z e.index)
    (hna : apply.needAdminPermission rq = false)
    (hk : apply.dispatchKind rq = .leaseRevoke) :
    kvModelSt γk (L ++ [e]) = kvModelSt γk L ∨
      ∃ i, rq.leaseRevoke = some i ∧ i ∈ (kvModelSt γk L).leases.ids ∧
        kvModelSt γk (L ++ [e]) = kvOpStep (.leaseRevoke i) (kvModelSt γk L) := by
  by_cases hs : revokeSkipped γk.c0 (kvClaim γk L) e
  · exact Or.inl (kvModelSt_snoc_skipped γk L e hs)
  by_cases hg : grantedAt γk rq L
  case neg =>
    have hkv : apply.authKVKind (apply.dispatchKind rq) = true := by rw [hk]; rfl
    left
    unfold kvModelSt
    rw [kvModelOn_snoc_refused γk L e rq ht hd hdec hna hkv hg,
      kvLeasesOn_snoc_refused γk L e rq ht hd hdec hna hkv hg]
  have hst : kvModelSt γk (L ++ [e]) = kvReqStep rq (kvModelSt γk L) :=
    kvModelOn_snoc_granted γk L e rq hch h0 ht hd hdec hidx hna (fun _ => hg) hs
      (capEntry_of_dec _ _ hdec (by simp [apply.cappedRefuses, apply.cappedRejectsRq, apply.cappedRejects, hk]))
  cases hr : rq.leaseRevoke with
  | none =>
    left
    rw [hst]
    simp [kvReqStep, reqKVOp, hk, hr]
  | some i =>
    have h2 : kvReqStep rq (kvModelSt γk L) = kvOpStep (.leaseRevoke i) (kvModelSt γk L) := by
      simp [kvReqStep, reqKVOp, hk, hr]
    by_cases hi : i ∈ (kvModelSt γk L).leases.ids
    · exact Or.inr ⟨i, rfl, hi, hst.trans h2⟩
    · left
      rw [hst, h2]
      simp [kvOpStep, hi]

/-- **A client's lease proposal's update at `au = false`** (`kv_prop_au_leaseC`'s, ported from `lease-kvswitch`
over the one invariant; #90, the deposited-update design, ledgers 2026-12-07 and 2026-12-08): a client's grant
or claim-`0` revocation, never skipped by the claim (`not_revokeSkipped_client`), steps the KV state by its
operation (`kvModelOn_snoc_granted`, every request granted with no `AuthEnable` committed); the commit fires the
client's update, its result left at the token `γc` at the state of the log before the entry, and steps the
deposits (`kvDep_client`); the entry is admitted (`commitOkOn_L`), of a good shape, claims nothing, no admin
step, and the grant's generated id's claim right goes to `kvGrantIds`. (Until then `kv_prop_au_grant_off`: the
invariant stepped the state whole through the share invariant, no client's update.) -/
theorem kv_prop_au_leaseC_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (hd : d ≠ []) (hdec : apply.irrDecode d = some rq) (hk : reqDataOk d rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id) (E : CoPset) (hE : ↑kvN ⊆ E)
    (hau : γk.au = false) (op : KVOp) (Q : KVState → IProp GF) (γc γg : GName) (τ0 : Rat)
    (hform : (grantPropOk γk.lm rq ∨ (revokePropOk γk.lm rq ∧ rq.leaseRevokeClaim = W64 0)) ∧
      rqShape γk.lm rq)
    (hop : reqKVOp rq = some op) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗
      (⌜rqRevGrantId γk.lm rq ≠ none⌝ → realTimeLbK γk τ0) -∗ grantIdOwn γk rq -∗
      grantDepOwn γk rq -∗ kvAu1 γk (kvOpStep op) Q ={E}=∗
      srvPropAu1 γ d (fun L => iprop(⌜cappedAt γk rq L⌝ ∨ (kvRes γc Q (kvModelSt γk L) ∗ grantOutK γk rq τ0 γg L))) := by
  have Hdisj := kvN_raftN
  have hkk : apply.dispatchKind rq = .leaseGrant ∨ apply.dispatchKind rq = .leaseRevoke := by
    rcases hform.1 with hg | hr
    · exact Or.inl hg.2.1
    · exact Or.inr hr.1.2.1
  have hwp : writePropOk γk.lm rq := by
    rcases hform.1 with hg | hr
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr hr.1)
  have hna := writePropOk_noAdmin γk.lm rq hwp
  have hns : apply.dispatchKind rq ≠ .leaseRevoke ∨ rq.leaseRevokeClaim = W64 0 := by
    rcases hform.1 with hg | hr
    · left; rw [hg.2.1]; decide
    · exact Or.inr hr.2
  have hdepE := kvDepN_sub_main (⊤ \ ↑srvRaftN) Hdisj
  have hk0 : apply.dispatchKind rq = .leaseGrant → ∀ g, rq.leaseGrant = some g → g.id ≠ W64 0 := by
    intro hk
    rcases hform.1 with hg | hr
    · exact hg.2.2.2.2
    · exact absurd hk (by rw [hr.1.2.1]; decide)
  iintro #Hinv #Hcl #Hreg #Hτ Hgo Hdep Hau
  iunfold kvAu1 at Hau
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #Hdi, #Hlt, -⟩
  iunfold leaseTimeInvK at Hlt
  icases Hlt with ⟨-, #Hpr, -⟩
  have HkvM' := kvMainN_sub_of kvN_raftN
  iinv Hinv with >Hi Hclose
  all_goals try exact HkvM'
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
  imod (fupd_mask_subseteq (kvN_diff_main (⊤ \ ↑srvRaftN))) with Hsb
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%σ, Hc, Hucl⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imodintro
  iexists L
  iframe HL
  isplit
  · iintro HL
    icases Hucl with ⟨Habort, -⟩
    imod Habort $$ [Hc] with Hau
    · iunfold etcdKV; iexact Hc
    imod Hsb with -
    imod Hclose $$ [HL Hσ Hh HG Heo] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
    imodintro
    iframe Hgo Hdep
    iexact Hau
  · iintro %e ⟨%He, HL⟩
    by_cases hcap : cappedAt γk rq L
    · -- (#89 step 3 P3) a grant capped at the commit: refused (`ErrNoSpace`), the state kept, the client's update
      -- put back unfired
      icases Hucl with ⟨Habort, -⟩
      imod Habort $$ [Hc] with -
      · iunfold etcdKV; iexact Hc
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
      have hdata : e.data ≠ [] := by rw [hed]; exact hd
      have hidxe : uint.Z γk.c0 < uint.Z e.index := by
        have := Hok.2.2.2.1
        omega
      have hcE := capEntry_of_cappedAt γk rq L e het hdata hidxe (by rw [hed]; exact hdec) hcap
      have hent : kvModel γk (L ++ [e]) = kvModel γk L := kvModel_snoc_capped γk L e hcE
      have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L := kvLeases_snoc_capped γk L e hcE
      imod Hsb with -
      ihave HG := (kvGrantDepM_off γk L hau).1 $$ HG
      iunfold kvGrantDep at HG
      icases HG with ⟨HG, HD⟩
      ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
      ihave HG' : kvGrantDepM γk (L ++ [e]) $$ [HG HD]
      · iapply (kvGrantDepM_off γk _ hau).2
        iunfold kvGrantDep
        iframe HG
        iunfold kvDepHalf at HD
        iunfold kvDepHalf
        unfold kvModelSt
        rw [hent, hentL]
        iexact HD
      have hsh : entryShapeOn γk.lm e :=
        ⟨fun _ => Or.inr ⟨rq, by rw [hed]; exact hdec, ⟨id, hid⟩, Or.inl hform.2⟩, fun h => absurd het h⟩
      ihave #Hecl : entryClaim γk.ids e $$ []
      · iunfold entryClaim
        iright
        iexists rq, id, γf, γk.ids.key
        rw [hed]
        iunfold idClaim at Hcl
        iframe Hcl Hreg
        ipureintro; exact ⟨hdec, hid⟩
      ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
      ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
      ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
        (entryPutsOk_of_data e d rq hed hdec hk)
        (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)))
        (Or.inr fun w => entryInW_of_data w e d rq hed hdec
          (reqInW_of_kind w rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
            (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
            (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide))) $$ Hw Hecl
        HentryLead
      imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide))) $$ Heo with Heo
      imod Hclose $$ [HL Hσ Hh HG' Heo] with -
      · inext
        iexists L ++ [e]
        rw [hent, hentL, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
        iframe HL Hσ Hh Hw' HG' Heo
        ipureintro
        exact kvInvOn_facts_snoc γ γk L e Hok hidx'
          (commitOkOn_L _ _ _ _ L e d rq hed hdec hwp)
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (writePropOk_nonCmp _ _ hwp)) (by omega)
          (fun _ rq' h' => by
            rw [hed, hdec] at h'; cases h'
            rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
      imodintro
      iintro !>
      ileft
      ipureintro; exact hcap
    icases Hucl with ⟨-, Hcommit⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
    have hnae : noAuthEnable γk.c0 L := noAuthEnable_of_noAdminAbove _ L (Hok.2.2.2.2.2.2.2.2.2 hau)
    imod ghostVar_update_halves (kvOpStep op σ) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
    imod Hcommit $$ [Hc] with HQ
    · iunfold etcdKV; isplitl [Hc]
      · iexact Hc
      · ipureintro; rw [← Hag]; exact kvRoom_modelOn γk L Hok.2.2.2.2.2.2.2.1
    imod kvRes_alloc γc Q σ _ $$ HQ with #HQ
    have hdata : e.data ≠ [] := by rw [hed]; exact hd
    have hidxe : uint.Z γk.c0 < uint.Z e.index := by
      have := Hok.2.2.2.1
      omega
    have hst : kvModelSt γk (L ++ [e]) = kvOpStep op σ := by
      show kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvOpStep op σ
      rw [kvModelOn_snoc_granted γk L e rq Hok.2.2.2.2.1 Hok.2.2.2.2.2.1.1 het hdata
        (by rw [hed]; exact hdec) hidxe hna (fun _ => grantedAt_of_noAE γk rq L hnae)
        (not_revokeSkipped_client hed hdec hns)
        (capEntry_of_not_cappedAt γk rq L e (by rw [hed]; exact hdec) hcap), Hag]
      unfold kvReqStep; rw [hop]
    -- the deposits stepped by the operation
    imod Hsb with -
    ihave HG := (kvGrantDepM_off γk L hau).1 $$ HG
    iunfold kvGrantDep at HG
    icases HG with ⟨HG, HD⟩
    iunfold kvDepHalf at HD
    imod kvDep_client γk rq op (kvModelSt γk L) _ hdepE hop hkk $$ Hdi HD Hdep with HD
    ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
    ihave ⟨%hnd, HG⟩ := kvGrantIds_nodup γk (L ++ [e]) $$ HG
    ihave HG' : kvGrantDepM γk (L ++ [e]) $$ [HG HD]
    · iapply (kvGrantDepM_off γk _ hau).2
      iunfold kvGrantDep
      iframe HG
      iunfold kvDepHalf
      rw [hst, ← Hag]; unfold kvModelSt
      iexact HD
    have hsh : entryShapeOn γk.lm e :=
      ⟨fun _ => Or.inr ⟨rq, by rw [hed]; exact hdec, ⟨id, hid⟩, Or.inl hform.2⟩, fun h => absurd het h⟩
    ihave #Hecl : entryClaim γk.ids e $$ []
    · iunfold entryClaim
      iright
      iexists rq, id, γf, γk.ids.key
      rw [hed]
      iunfold idClaim at Hcl
      iframe Hcl Hreg
      ipureintro; exact ⟨hdec, hid⟩
    ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
    ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)))
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec
        (reqInW_of_kind w rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
          (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
          (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide))) $$ Hw Hecl
      HentryLead
    -- (#90 pg67, pg69) the grant's commit output
    have hme : entryRevGrantId γk.lm e = rqRevGrantId γk.lm rq := by
      unfold entryRevGrantId; rw [if_pos het, hed, hdec]; rfl
    have hT : kvLeases γk (L ++ [e]) = (kvOpStep op (kvModelSt γk L)).leases := by
      rw [show kvLeases γk (L ++ [e]) = (kvModelSt γk (L ++ [e])).leases from rfl, hst, ← Hag]; try rfl
    icases Heo with ⟨Heo, Hgs, Hda⟩
    ihave Hda := disarmLogOk_snoc_no (GF := GF) γk L e (entryNoDisarm_of_kind hed hdec
      (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)) $$ Hda
    imod (eoGsInvK_snocK_grant (GF := GF) γk γ L e rq τ0 γg _ promoN_sub_main Hok.2.2.2.2.2.2.2.1
      (fun P Pr h => kvClaim_eqv γ γk P Pr h Hok.2.2.2.1) Hok.2.2.2.2.2.2.1 hme hnd
      (grant_lease_in γk L e rq op Hok.2.2.2.2.2.1.2 hop hT hme hnd hk0)
      (fun P x hrev hx => kvLeases_grant_fresh γk P Hok.2.2.2.2.2.1.2 hrev x hx)) $$ Hpr Hτ HL Heo Hgs
      with ⟨HL, Heo, Hgs, #Hout⟩
    imod Hclose $$ [HL Hσ Hh HG' Heo Hgs Hda] with -
    · inext
      iexists L ++ [e]
      rw [show kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvOpStep op σ from hst,
        admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
      iframe HL Hσ Hh Hw' HG' Heo Hgs Hda
      ipureintro
      exact kvInvOn_facts_snoc γ γk L e Hok hidx'
        (commitOkOn_L _ _ _ _ L e d rq hed hdec hwp)
        (cmpEntryOk_nonCmp γk L e d _ hed hdec (writePropOk_nonCmp _ _ hwp)) (by omega)
        (fun _ rq' h' => by
          rw [hed, hdec] at h'; cases h'
          rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
    imodintro
    iintro !>
    iright
    iframe Hout
    rw [show kvModelSt γk L = σ from Hag]
    iexact HQ

/-- When auth is enabled the workload can provide an expiry update directly. It is
used at most once, for the lease named by this request. The auth-off path instead
takes the update deposited at grant time. -/
def expiryUpdateOn (γk : KVNames) (rq : apply.IRRModel) : IProp GF :=
  iprop(⌜γk.au = true⌝ -∗ ∀ lid : w64, ⌜rq.leaseRevoke = some lid⌝ -∗ depositAU γk lid)

/-- Commit an expiry revocation in either auth mode. Only the live, accepted case spends
an update. Its evidence combines the original expiry observation and the log at commit. -/
theorem kv_prop_au_expiry (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (hd : d ≠ []) (hdec : apply.irrDecode d = some rq) (hk : reqDataOk d rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id) (E : CoPset) (hE : ↑kvN ⊆ E)
    (hform : revokePropOk γk.lm rq ∧ rq.leaseRevokeClaim ≠ W64 0 ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗ revokeEvOwn γk rq -∗
      expiryUpdateOn γk rq ={E}=∗
      srvPropAu1 γ d (fun _ => iprop(True)) := by
  have Hdisj := kvN_raftN
  have hkk : apply.dispatchKind rq = .leaseRevoke := hform.1.2.1
  have hrev : γk.lm = .revocable := hform.1.1
  have hwp : writePropOk γk.lm rq := Or.inr (Or.inr hform.1)
  have hna := writePropOk_noAdmin γk.lm rq hwp
  have hdepE := kvDepN_sub_main (⊤ \ ↑srvRaftN) Hdisj
  iintro #Hinv #Hcl #Hreg Hev Hon
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #Hdi, -⟩
  have HkvM' := kvMainN_sub_of kvN_raftN
  iinv Hinv with >Hi Hclose
  all_goals try exact HkvM'
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ Hh HG Heo] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
    imodintro
    iframe Hev Hon
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
    have hdata : e.data ≠ [] := by rw [hed]; exact hd
    have hidxe : uint.Z γk.c0 < uint.Z e.index := by
      have := Hok.2.2.2.1
      omega
    iunfold kvGrantDepM at HG
    icases HG with ⟨HG, HD⟩
    rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]
    -- (#90 S9) the requested log with the entry, for the commit's half of the expiry evidence
    ihave #Hlb := (show srvRLog (GF := GF) γ (L ++ [e]) ⊢ monoListLbOwn γ.raft.log (L ++ [e]) from
      monoListLbOwn_get γ.raft.log _ (L ++ [e])) $$ HL
    -- the KV state and the deposits stepped: a skipped revocation, or one of no live lease, keeps them; one of a
    -- live lease fires the lease's deposit, with the credit and the evidence its proposal handed, finished at the
    -- commit (#90 S9, `expiryEvK_of_commit`: the revocation's claim is the log's, the lease gone for good)
    ihave Hstep : iprop(|={(⊤ \ ↑srvRaftN) \ ↑kvMainN}=>
        ghostVar γk.st (1 : Qp).half (kvModelSt γk (L ++ [e])) ∗
        kvDepHalfM γk (L ++ [e])) $$ [Hσ HD Hev Hon]
    · rcases kvModelStOn_snoc_revoke γk L e rq Hok.2.2.2.2.1 Hok.2.2.2.2.2.1.1 het hdata
          (by rw [hed]; exact hdec) hidxe hna hkk with hst | ⟨lid, hlid, hlive, hst⟩
      · imodintro
        rw [hst]
        iframe Hσ
        unfold kvDepHalfM kvDepHalf
        rw [hst]
        iexact HD
      · have hx : rqExpiryId rq = some lid := by
          unfold rqExpiryId; rw [if_pos ⟨hkk, hform.2.1⟩, hlid]
        ihave ⟨Hlc, Hp⟩ := (revokeEvOwn_some γk rq lid hx).1 $$ Hev
        have hns : ¬ revokeSkipped γk.c0 (kvClaim γk L) e := by
          intro hs
          have h1 := kvModelSt_snoc_skipped γk L e hs
          rw [h1] at hst
          have h2 := kvOpStep_revoke_out _ lid hlive
          rw [← hst] at h2
          exact h2 hlive
        have hc : kvClaim γk L = rq.leaseRevokeClaim := by
          exact Classical.byContradiction fun hne =>
            hns ⟨het, hdata, hidxe, rq, by rw [hed]; exact hdec, hkk, hform.2.1, fun h => hne h.symm⟩
        have hlen : L.length < 2 ^ 64 := by
          have := Hok.2.2.2.2.2.2.2.1.2
          omega
        have hmono : ∀ P, P <+: L → uint.Z (kvClaim γk P) ≤ uint.Z rq.leaseRevokeClaim := by
          intro P hP
          rw [← hc]
          exact kvClaim_mono_prefix γk P L hP hlen
        have Hcm := expiryEvK_of_commit (GF := GF) γk _ lid rq.leaseRevokeClaim L e (promiseClaim_law_holds γk) hc
          hmono (kvLeases_revoked_gone γk L e lid Hok.2.2.2.2.2.1.2 hrev hlive hst)
        rw [Hok.2.2.2.2.2.2.1] at Hcm
        ihave #HGe : expiryEvK γk lid $$ [Hp]
        · iapply Hcm
          isplitl []
          · iexact Hlb
          · iexact Hp
        have hin : lid ∈ depIds γk (kvModelSt γk L) := by
          unfold depIds; rw [if_pos hrev]; exact hlive
        ihave Htake : iprop(|={(⊤ \ ↑srvRaftN) \ ↑kvMainN}=>
            kvDepHalfM γk (L ++ [e]) ∗ depositAU γk lid) $$ [HD Hon Hlc]
        · by_cases hau : γk.au = true
          · unfold kvDepHalfM
            simp only [ite_eq_left hau]
            imodintro
            isplitr
            · itrivial
            iunfold expiryUpdateOn at Hon
            iapply Hon
            · ipureintro; exact hau
            · ipureintro; exact hlid
          · unfold kvDepHalfM kvDepHalf
            simp only [ite_eq_right hau]
            rw [hst, depIds_revoke]
            iapply kvDep_take γk _ lid hin _ hdepE $$ Hdi HD Hlc
        imod Htake with ⟨HD, Hdep⟩
        iunfold depositAU at Hdep
        icases Hdep with ⟨%Qd, Hau⟩
        iunfold kvAu1G at Hau
        imod (fupd_mask_subseteq (kvN_diff_main (⊤ \ ↑srvRaftN))) with Hmask2
        ihave Hacc := aupd_aacc $$ Hau
        unfold atomic_acc
        imod Hacc with Hacc
        isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
        icases Hacc with ⟨%σ, Hc, Hucl⟩
        iunfold etcdKV at Hc
        ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
        subst Hag
        icases Hucl with ⟨-, Hcommit⟩
        isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
        imod ghostVar_update_halves (kvModelSt γk (L ++ [e])) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
        imod Hcommit $$ [Hc] with -
        · iunfold etcdKV
          rw [← hst]
          iframe Hc HGe
          ipureintro; exact kvRoom_modelOn γk L Hok.2.2.2.2.2.2.2.1
        imod Hmask2 with -
        imodintro
        iframe Hσ HD
    imod Hstep with ⟨Hσ, HD⟩
    have hsh : entryShapeOn γk.lm e :=
      ⟨fun _ => Or.inr ⟨rq, by rw [hed]; exact hdec, ⟨id, hid⟩, Or.inl hform.2.2⟩, fun h => absurd het h⟩
    ihave #Hecl : entryClaim γk.ids e $$ []
    · iunfold entryClaim
      iright
      iexists rq, id, γf, γk.ids.key
      rw [hed]
      iunfold idClaim at Hcl
      iframe Hcl Hreg
      ipureintro; exact ⟨hdec, hid⟩
    ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (by rw [hkk]; decide)
    ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rw [hkk]; decide)))
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec
        (reqInW_of_kind w rq (by rw [hkk]; decide) (by rw [hkk]; decide) (by rw [hkk]; decide))) $$ Hw Hecl
      HentryLead
    ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk rq (by rw [hkk]; decide)
    ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
    ihave HG' : kvGrantDepM γk (L ++ [e]) $$ [HG HD]
    · iunfold kvGrantDepM
      iframe HG HD
    imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (by rw [hkk]; decide))) $$ Heo with Heo
    imod Hclose $$ [HL Hσ Hh HG' Heo] with -
    · inext
      iexists L ++ [e]
      rw [admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna,
        show kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvModelSt γk (L ++ [e]) from rfl]
      iframe HL Hσ Hh Hw' HG' Heo
      ipureintro
      exact kvInvOn_facts_snoc γ γk L e Hok hidx'
        (commitOkOn_L _ _ _ _ L e d rq hed hdec hwp)
        (cmpEntryOk_nonCmp γk L e d _ hed hdec (writePropOk_nonCmp _ _ hwp)) (by omega)
        (fun _ rq' h' => by
          rw [hed, hdec] at h'; cases h'
          rw [hkk]; decide)
    imodintro
    iintro !>
    itrivial

/-- **A lease-primary claim's proposal update at `au = false`** (`kv_prop_au_primary`'s, over the merged
`kvInv`; lease timing S5 stage B): no write, so the commit keeps the model and its table and needs no
client's update nor the share; the entry is admitted (`commitOkOn_plainP`) and claims nothing. -/
theorem kv_prop_au_primary_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (rq : apply.IRRModel) (hdec : apply.irrDecode d = some rq) (hk : reqDataOk d rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (E : CoPset) (hE : ↑kvN ⊆ E)
    (hform : (primaryPropOk rq ∨ alarmPropOk rq) ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗
      primaryStamp γ.raft.cl rq -∗ disarmPropOk γk rq ={E}=∗
      srvPropAu1 γ d (fun _ => iprop(True)) := by
  have hkk : apply.dispatchKind rq = .leasePrimary ∨ apply.dispatchKind rq = .alarm :=
    hform.1.imp (fun h => h.1) (fun h => h.1)
  have hnw : ¬ writeKind (apply.dispatchKind rq) :=
    hform.1.elim (primaryPropOk_nonwrite rq) (alarmPropOk_nonwrite rq)
  have hna : apply.needAdminPermission rq = false := plainP_noAdmin rq (Or.inr hform.1)
  iintro #Hinv #Hcl #Hreg #Hlead #Hdp
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM' := kvMainN_sub_of kvN_raftN
  iinv Hinv with >Hi Hclose
  all_goals try exact HkvM'
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ Hh HG Heo] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
    have hdec' : apply.irrDecode e.data = some rq := by rw [hed]; exact hdec
    have hent : kvModel γk (L ++ [e]) = kvModel γk L :=
      kvModelOn_snoc_nonwrite γk L e rq hdec' hna hnw
    have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L :=
      kvLeasesOn_snoc_nonwrite γk L e rq hdec' hna hnw
    have hsh : entryShapeOn γk.lm e :=
      ⟨fun _ => Or.inr ⟨rq, hdec', ⟨id, hid⟩, Or.inl hform.2⟩, fun h => absurd het h⟩
    ihave #Hecl : entryClaim γk.ids e $$ []
    · iunfold entryClaim
      iright
      iexists rq, id, γf, γk.ids.key
      rw [hed]
      iunfold idClaim at Hcl
      iframe Hcl Hreg
      ipureintro; exact ⟨hdec, hid⟩
    ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)))
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec (reqInW_of_nonwrite w rq hnw)) $$ Hw Hecl
      HentryLead
    ihave HG := kvGrantDepM_snoc_keep γk L e (entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
      rw [hed, hdec] at h'; cases h'
      exact plainP_nonGrant γk.lm _ (Or.inr hform.1)))
      (by unfold kvModelSt; rw [hent, hentL]) $$ HG
    ihave Heo := (eoGsInvK_snocK_alarm (GF := GF) γk L e rq Hok.2.2.2.2.2.2.2.1 hdec') $$ Hdp Heo
    imod Heo
    imod Hclose $$ [HL Hσ Hh HG Heo] with -
    · inext
      iexists L ++ [e]
      rw [hent, hentL, admStates_snoc_noadmin γk L e rq hdec' hna]
      iframe HL Hσ Hh Hw' HG Heo
      ipureintro
      exact kvInvOn_facts_snoc γ γk L e Hok hidx'
        (commitOkOn_plainP _ _ _ _ L e d rq hed hdec (Or.inr hform.1))
        (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainP_nonCmp _ (Or.inr hform.1))) (by omega)
        (fun _ rq' h' => by
          rw [hdec'] at h'; cases h'
          rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
    imodintro
    iintro !>
    itrivial

/-- **A proposal's update at the deployment's auth setting `false`, from the one KV invariant**
(`kv_prop_au`'s): a write proposal's (`kv_prop_auW_off`), a compaction's (`kv_prop_au_cmp_on`: the
compaction form is `reqPropOkOn`'s), a client's grant or revocation (`kv_prop_au_leaseC_off`) or the
server's expiry revocation (`kv_prop_au_expiry_off`; #90, ported from `lease-kvswitch`). -/
theorem kv_prop_au_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) (hd : d ≠ []) (hdec : apply.irrDecode d = some rq)
    (hk : reqDataOk d rq) (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE : ↑kvN ⊆ E) (hau : γk.au = false) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗
      idRegd γk.ids id -∗ primaryStamp γ.raft.cl rq -∗ reqPropOk γk rq Qr ={E}=∗ srvPropAu1 γ d Qr := by
  iintro #Hinv #Hcl #Hreg #Hlead Hok
  iunfold reqPropOk at Hok
  icases Hok with (Hok | ⟨%Hc, %r, %hr, #Hr⟩ | Hgo | %Hl | ⟨%Ha, #Hdp⟩)
  rotate_right
  · obtain ⟨hl, hs, hQ⟩ := Ha
    subst hQ
    iapply (kv_prop_au_primary_off γ γk d rq hdec hk id γf hid E hE ⟨Or.inr hl, hs⟩) $$ Hinv Hcl Hreg Hlead Hdp
  rotate_right
  · obtain ⟨hl, hs, hQ⟩ := Hl
    subst hQ
    iapply (kv_prop_au_primary_off γ γk d rq hdec hk id γf hid E hE ⟨Or.inl hl, hs⟩) $$ Hinv Hcl Hreg Hlead []
    iunfold disarmPropOk
    ileft; ipureintro
    intro hd
    have h := hl.1; rw [hd.1] at h; cases h
  · iapply (kv_prop_auW_off γ γk d rq Qr hd hdec hk id γf hid ha E hE hau) $$ Hinv Hcl Hreg Hok
  · obtain ⟨hcp, hs, hQ⟩ := Hc
    subst hQ
    iapply (kv_prop_au_cmp_on γ γk d rq hdec hk id γf hid ha E hE r hr ⟨hcp, hs⟩)
      $$ Hinv Hcl Hreg Hr
  · iunfold reqPropOkL at Hgo
    icases Hgo with (⟨%op, %Q, %γc, %γg, %τ0, %Hg, #Hτ, Hgo, Hdep, Hau⟩ | ⟨%Hx, Hev⟩)
    · -- (#90) a client's grant or revocation
      obtain ⟨hg, hs, hop, hQ⟩ := Hg
      subst hQ
      iapply (kv_prop_au_leaseC_off γ γk d rq hd hdec hk id γf hid E hE hau op Q γc γg τ0 ⟨hg, hs⟩ hop)
        $$ Hinv Hcl Hreg Hτ Hgo Hdep Hau
    · -- the server's expiry revocation
      obtain ⟨hr, hcl, hs, hQ⟩ := Hx
      subst hQ
      iapply (kv_prop_au_expiry γ γk d rq hd hdec hk id γf hid E hE ⟨hr, hcl, hs⟩)
        $$ Hinv Hcl Hreg Hev
      iunfold expiryUpdateOn
      iintro %hon
      simp [hau] at hon

/-- The result predicates `reqPropOk` admits are ones the server's two logs agree on, over the one
KV invariant (`reqPropOk_qinv`'s: they are of the KV model of the log, `kvOn_qinv`). -/
theorem reqPropOk_qinvOn (γ : ServerRaftNames) (γk : KVNames) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) :
    reqPropOk (GF := GF) γk rq Qr ⊢ reqPropOk γk rq Qr ∗ (kvInv γ γk -∗ srvQInv γ Qr) := by
  refine (persistent_entails_left (reqPropOk_shape γk rq Qr)).trans ?_
  iintro ⟨Hok, %Hq⟩
  obtain ⟨Q, rfl⟩ := Hq
  iframe Hok
  iintro #Hinv
  have h : (fun L => Q (kvModelSt γk L) (kvAlarms γk.c0 L) (kvClaim γk L)) = (fun L =>
      (fun (x : OnState) (_ : List auth.AuthState) (al : AlarmSet) (c : w64) =>
      Q (kvStateOf x.2.1 x.2.2) al c) (kvFold γk L) (admStates γk L) (kvAlarms γk.c0 L) (kvClaim γk L)) := rfl
  rw [h]
  iapply kvOn_qinv γ γk (fun x _ al c => Q (kvStateOf x.2.1 x.2.2) al c) $$ Hinv

end lemmas

end EtcdGrove
end Perennial
