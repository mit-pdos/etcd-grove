/-
**A proposal's update at the deployment's auth setting `false`, over the one KV invariant** (no-mode N3
m5a, 2026-12-06): `kv_prop_au`'s, over the merged `kvInv` (`KVAuthModel`), for the proposals of the
off permits (`reqPropOk`: plain requests, a compaction, a grant or a revocation). At `γk.au = false`
the invariant keeps no admin entry committed above `c0` (`noAdminAbove`, the m5a amendment), so no
`AuthEnable` (`noAuthEnable`), the fold's auth state is disabled and every request granted
(`grantedAt_of_noAE`); the off permits propose no admin request, so the appended entry keeps it
(`kvInvOn_facts_snoc`'s `hae`): that fact is preserved here, not assumed.
A client's update (`kvOpAu`, `kvOpAu1`) refutes a granting cluster through the share invariant
(`kvSt_client_lg`, the clause `lg ∧ au = false`), so the state it fires at has the empty lease table
and is the off result's (`kvStateOf (kvModel γk L)`).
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
    ⊢ kvWork (GF := GF) cfg γk L -∗ entryClaim γk.ids e -∗ kvWlIs γk wl -∗
      kvWork cfg γk (L ++ [e]) := by
  iintro Hw #He #Hpin'
  iunfold kvWork at Hw
  icases Hw with ⟨%Hsh, #Hcl, %wl', #Hpin, %Hwl⟩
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
  · iapply BigSepL.bigSepL_snoc.2
    iframe Hcl He
  iexists wl
  iframe Hpin
  ipureintro
  exact ⟨kvWlOk_snoc Hwl.1 hw, Hwl.2⟩

/-- **A write proposal's update at `au = false`** (`kv_prop_auW`'s, over the merged `kvInv`). -/
theorem kv_prop_auW_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) (hd : d ≠ []) (hdec : apply.irrDecode d = some rq)
    (hk : apply.irrPutsLe etcdKeyMax rq)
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
  icases Hinv with ⟨#Hinv, #HinvSh0⟩
  ihave #HinvSh : □ (⌜γk.lg = true⌝ → kvShareInv γk) $$ []
  · iintro !> %h; iapply HinvSh0; ipureintro; exact ⟨h, hau⟩
  have HkvM' := kvMainN_sub_of kvN_raftN
  -- the appended entry is no `AuthEnable` (the off permits propose plain requests)
  have hae : ∀ (e : EntryModel), e.data = d → plainReq rq → γk.au = false → ∀ rq',
      apply.irrDecode e.data = some rq' → adminDispatchKind (apply.dispatchKind rq') = false :=
    fun e hed hp _ rq' h' => by
      rw [hed, hdec] at h'; cases h'; exact putgetKind_noAdmin _ hp.2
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
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists L
    iframe HL
    isplit
    · iintro HL
      imod Hmask with -
      imod Hclose $$ [HL Hσ Hh HG] with -
      · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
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
      ihave #Hw' := kvWorkOn_snoc γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        (Or.inr fun w => entryInW_of_data w e d rq hed hdec (reqInW_of_nonwrite w rq hnw))
        $$ Hw (Hecl $$ %e %hed)
      ihave HG := kvGrantIds_snoc_keep γk L e (entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
        rw [hed, hdec] at h'; cases h'
        exact plainReqL_nonGrant _ _ (plainReqL_of_plainReq γk.lm _ hplain))) $$ HG
      imod Hclose $$ [HL Hσ Hh HG] with -
      · inext
        iexists L ++ [e]
        rw [hent, hentL, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec)
          (plainReq_noAdminP rq hplain)]
        iframe HL Hσ Hh Hw' HG
        ipureintro
        exact kvInvOn_facts_snoc γ γk L e Hok hidx'
          (commitOkOn_plain _ _ _ _ L e d rq hed hdec hplain)
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainReq_nonCmp _ hplain)) (by omega)
          (hae e hed hplain)
      imodintro
      iintro !>
      itrivial
  · -- a plain write, with its client's update (persistent, or fired at most once)
    obtain ⟨hplain, hop, hshape, hQr⟩ := Hop
    subst hQr
    have hna := plainReq_noAdminP rq hplain
    iunfold kvOpAu at Hau
    iunfold kvAu at Hau
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iinv Hinv with >Hi Hclose
    all_goals try exact HkvM'
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
    imod kvShare_open γk (⊤ \ ↑srvRaftN) Hdisj $$ HinvSh with ⟨Hso, Hsb⟩
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    -- (C): a client's half refutes a granting cluster
    ihave %Hlg := kvSt_client_lg γk _ _ $$ Hso Hσ Hc
    have hlt : kvLeases γk L = [] := kvLeasesOn_none γk L (KVNames.lm_of_lg_false Hlg ▸ Hok.1)
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    imodintro
    iexists L
    iframe HL
    isplit
    · iintro HL
      icases Hucl with ⟨Habort, -⟩
      imod Habort $$ [Hc] with Hau
      · iunfold etcdKV; iexact Hc
      imod Hsb $$ Hso with -
      imod Hclose $$ [HL Hσ Hh HG] with -
      · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
      imodintro
      itrivial
    · iintro %e ⟨%He, HL⟩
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
            (fun h => by rcases hplain.2 with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h)), Hag]
        unfold kvReqStep; rw [hop]
      ihave #Hw' := kvWorkOn_snoc_pin γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed) Hpin
      ihave Hgo := grantIdOwn_plain (GF := GF) γk rq hplain
      ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
      imod Hsb $$ Hso with -
      imod Hclose $$ [HL Hσ Hh HG] with -
      · inext
        iexists L ++ [e]
        rw [hst, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
        iframe HL Hσ Hh Hw' HG
        ipureintro
        exact kvInvOn_facts_snoc γ γk L e Hok hidx'
          (commitOkOn_plain _ _ _ _ L e d rq hed hdec hplain)
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainReq_nonCmp _ hplain)) (by omega)
          (hae e hed hplain)
      have hσ : kvStateOf (kvModel γk L) [] = σ := by rw [← hlt]; exact Hag
      imodintro
      iintro !>
      rw [hσ]
      iexact HQ

  · -- a plain write, with its client's update (persistent, or fired at most once)
    obtain ⟨hplain, hop, hshape, hQr⟩ := Hop
    subst hQr
    have hna := plainReq_noAdminP rq hplain
    iunfold kvOpAu1 at Hau
    iunfold kvAu1 at Hau
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iinv Hinv with >Hi Hclose
    all_goals try exact HkvM'
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
    imod kvShare_open γk (⊤ \ ↑srvRaftN) Hdisj $$ HinvSh with ⟨Hso, Hsb⟩
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    -- (C): a client's half refutes a granting cluster
    ihave %Hlg := kvSt_client_lg γk _ _ $$ Hso Hσ Hc
    have hlt : kvLeases γk L = [] := kvLeasesOn_none γk L (KVNames.lm_of_lg_false Hlg ▸ Hok.1)
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    imodintro
    iexists L
    iframe HL
    isplit
    · iintro HL
      icases Hucl with ⟨Habort, -⟩
      imod Habort $$ [Hc] with Hau
      · iunfold etcdKV; iexact Hc
      imod Hsb $$ Hso with -
      imod Hclose $$ [HL Hσ Hh HG] with -
      · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
      imodintro
      iexact Hau
    · iintro %e ⟨%He, HL⟩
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
      have hdata : e.data ≠ [] := by rw [hed]; exact hd
      have hidxe : uint.Z γk.c0 < uint.Z e.index := by
        have := Hok.2.2.2.1
        omega
      have hst : kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvOpStep op σ := by
        rw [kvModelOn_snoc_granted γk L e rq Hok.2.2.2.2.1 Hok.2.2.2.2.2.1.1 het hdata
          (by rw [hed]; exact hdec) hidxe hna (fun _ => grantedAt_of_noAE γk rq L hnae)
          (not_revokeSkipped_of_dec (by rw [hed]; exact hdec)
            (fun h => by rcases hplain.2 with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h)), Hag]
        unfold kvReqStep; rw [hop]
      ihave #Hw' := kvWorkOn_snoc_pin γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed) Hpin
      ihave Hgo := grantIdOwn_plain (GF := GF) γk rq hplain
      ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
      imod Hsb $$ Hso with -
      imod Hclose $$ [HL Hσ Hh HG] with -
      · inext
        iexists L ++ [e]
        rw [hst, admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
        iframe HL Hσ Hh Hw' HG
        ipureintro
        exact kvInvOn_facts_snoc γ γk L e Hok hidx'
          (commitOkOn_plain _ _ _ _ L e d rq hed hdec hplain)
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainReq_nonCmp _ hplain)) (by omega)
          (hae e hed hplain)
      have hσ : kvStateOf (kvModel γk L) [] = σ := by rw [← hlt]; exact Hag
      imod kvRes_alloc γc Q σ _ $$ HQ with #HQ
      imodintro
      iintro !>
      rw [hσ]
      iexact HQ

/-- **A grant's or a revocation's proposal update at `au = false`** (`kv_prop_au_grant`'s, over the
merged `kvInv`): the invariant owns the KV state's ghost variable whole (its half and the share
invariant's), and steps it to the model of the log with the entry. -/
theorem kv_prop_au_grant_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (rq : apply.IRRModel) (hdec : apply.irrDecode d = some rq) (hk : apply.irrPutsLe etcdKeyMax rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (E : CoPset) (hE : ↑kvN ⊆ E) (hau : γk.au = false)
    (hform : (grantPropOk γk.lm rq ∨ revokePropOk γk.lm rq) ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗ grantIdOwn γk rq ={E}=∗
      srvPropAu1 γ d (fun _ => iprop(True)) := by
  have Hdisj := kvN_raftN
  have hlm : γk.lm ≠ .none := by
    rcases hform.1 with hg | hr
    · exact hg.1
    · rw [hr.1]; decide
  have hlg : γk.lg = true := KVNames.lg_true_of_lm hlm
  have hkk : apply.dispatchKind rq = .leaseGrant ∨ apply.dispatchKind rq = .leaseRevoke := by
    rcases hform.1 with hg | hr
    · exact Or.inl hg.2.1
    · exact Or.inr hr.2.1
  have hwp : writePropOk γk.lm rq := by
    rcases hform.1 with hg | hr
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr hr)
  have hna := writePropOk_noAdmin γk.lm rq hwp
  iintro #Hinv #Hcl #Hreg Hgo
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh0⟩
  ihave #HinvSh : □ (⌜γk.lg = true⌝ → kvShareInv γk) $$ []
  · iintro !> %h; iapply HinvSh0; ipureintro; exact ⟨h, hau⟩
  have HkvM' := kvMainN_sub_of kvN_raftN
  iinv Hinv with >Hi Hclose
  all_goals try exact HkvM'
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod kvShare_open γk (⊤ \ ↑srvRaftN) Hdisj $$ HinvSh with ⟨Hso, Hsb⟩
  iunfold kvShareOwn at Hso
  icases Hso with (%h | ⟨%σs, Hs⟩)
  · rw [hlg] at h; cases h
  ihave %Hags := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hs
  subst Hags
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hsb $$ [Hs] with -
    · iunfold kvShareOwn; iright; iexists kvStateOf (kvModel γk L) (kvLeases γk L); iexact Hs
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
    imod ghostVar_update_halves (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) γk.st _ _
      $$ Hσ Hs with ⟨Hσ, Hs⟩
    imod Hsb $$ [Hs] with -
    · iunfold kvShareOwn; iright
      iexists kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])); iexact Hs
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
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)))
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec
        (reqInW_of_kind w rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
          (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
          (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide))) $$ Hw Hecl
    ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext
      iexists L ++ [e]
      rw [admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
      iframe HL Hσ Hh Hw' HG
      ipureintro
      exact kvInvOn_facts_snoc γ γk L e Hok hidx'
        (commitOkOn_L _ _ _ _ L e d rq hed hdec hwp)
        (cmpEntryOk_nonCmp γk L e d _ hed hdec (writePropOk_nonCmp _ _ hwp)) (by omega)
        (fun _ rq' h' => by
          rw [hed, hdec] at h'; cases h'
          rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
    imodintro
    iintro !>
    itrivial

/-- **A lease-primary claim's proposal update at `au = false`** (`kv_prop_au_primary`'s, over the merged
`kvInv`; lease timing S5 stage B): no write, so the commit keeps the model and its table and needs no
client's update nor the share; the entry is admitted (`commitOkOn_plainP`) and claims nothing. -/
theorem kv_prop_au_primary_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (rq : apply.IRRModel) (hdec : apply.irrDecode d = some rq) (hk : apply.irrPutsLe etcdKeyMax rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (E : CoPset) (hE : ↑kvN ⊆ E)
    (hform : primaryPropOk rq ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id ={E}=∗
      srvPropAu1 γ d (fun _ => iprop(True)) := by
  have hkk : apply.dispatchKind rq = .leasePrimary := hform.1.1
  have hnw := primaryPropOk_nonwrite rq hform.1
  have hna : apply.needAdminPermission rq = false := plainP_noAdmin rq (Or.inr hform.1)
  iintro #Hinv #Hcl #Hreg
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM' := kvMainN_sub_of kvN_raftN
  iinv Hinv with >Hi Hclose
  all_goals try exact HkvM'
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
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
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rw [hkk]; decide)))
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec (reqInW_of_nonwrite w rq hnw)) $$ Hw Hecl
    ihave HG := kvGrantIds_snoc_keep γk L e (entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
      rw [hed, hdec] at h'; cases h'
      exact plainP_nonGrant γk.lm _ (Or.inr hform.1))) $$ HG
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext
      iexists L ++ [e]
      rw [hent, hentL, admStates_snoc_noadmin γk L e rq hdec' hna]
      iframe HL Hσ Hh Hw' HG
      ipureintro
      exact kvInvOn_facts_snoc γ γk L e Hok hidx'
        (commitOkOn_plainP _ _ _ _ L e d rq hed hdec (Or.inr hform.1))
        (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainP_nonCmp _ (Or.inr hform.1))) (by omega)
        (fun _ rq' h' => by
          rw [hdec'] at h'; cases h'
          rw [hkk]; decide)
    imodintro
    iintro !>
    itrivial

/-- **A proposal's update at the deployment's auth setting `false`, from the one KV invariant**
(`kv_prop_au`'s): a write proposal's (`kv_prop_auW_off`), a compaction's (`kv_prop_au_cmp_on`: the
compaction form is `reqPropOkOn`'s), a grant's or a revocation's (`kv_prop_au_grant_off`). -/
theorem kv_prop_au_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) (hd : d ≠ []) (hdec : apply.irrDecode d = some rq)
    (hk : apply.irrPutsLe etcdKeyMax rq) (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE : ↑kvN ⊆ E) (hau : γk.au = false) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗
      idRegd γk.ids id -∗ reqPropOk γk rq Qr ={E}=∗ srvPropAu1 γ d Qr := by
  iintro #Hinv #Hcl #Hreg Hok
  iunfold reqPropOk at Hok
  icases Hok with (Hok | ⟨%Hc, %r, %hr, #Hr⟩ | ⟨%Hg, Hgo⟩ | %Hl)
  rotate_right
  · obtain ⟨hl, hs, hQ⟩ := Hl
    subst hQ
    iapply (kv_prop_au_primary_off γ γk d rq hdec hk id γf hid E hE ⟨hl, hs⟩) $$ Hinv Hcl Hreg
  · iapply (kv_prop_auW_off γ γk d rq Qr hd hdec hk id γf hid ha E hE hau) $$ Hinv Hcl Hreg Hok
  · obtain ⟨hcp, hs, hQ⟩ := Hc
    subst hQ
    iapply (kv_prop_au_cmp_on γ γk d rq hdec hk id γf hid ha E hE r hr ⟨hcp, hs⟩)
      $$ Hinv Hcl Hreg Hr
  · obtain ⟨hg, hs, hQ⟩ := Hg
    subst hQ
    iapply (kv_prop_au_grant_off γ γk d rq hdec hk id γf hid E hE hau ⟨hg, hs⟩) $$ Hinv Hcl Hreg Hgo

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
  have h : (fun L => Q (kvModel γk L)) = (fun L => (fun (x : OnState) (_ : List auth.AuthState) => Q x.2.1)
      (kvFold γk L) (admStates γk L)) := rfl
  rw [h]
  iapply kvOn_qinv γ γk (fun x _ => Q x.2.1) $$ Hinv

end lemmas

end EtcdGrove
end Perennial
