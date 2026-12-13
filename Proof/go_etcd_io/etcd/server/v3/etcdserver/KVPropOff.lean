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

/-- (#90 keepAliveOnce N) **A lease the KV state loses** is the one its operation revokes. -/
theorem kvOpStep_ids_lost (op : KVOp) (σ : KVState) (x : w64) (h1 : x ∈ σ.leases.ids)
    (h2 : x ∉ (kvOpStep op σ).leases.ids) : op = .leaseRevoke x := by
  cases op with
  | leaseGrant i t =>
    exfalso; apply h2; simp only [kvOpStep]; split
    · simp only [LeaseTable.ids, List.map_append, List.mem_append] at h1 ⊢; exact Or.inl h1
    · exact h1
  | leaseRevoke i =>
    by_cases hx : x = i
    · rw [hx]
    · exfalso; apply h2; simp only [kvOpStep]; split
      · simp only [LeaseTable.ids, List.mem_map, List.mem_filter] at h1 ⊢
        obtain ⟨p, hp, hpx⟩ := h1
        exact ⟨p, ⟨hp, by simp [hpx, hx]⟩, hpx⟩
      · exact h1
  | put o => exact absurd (by rw [kvOpStep_leases_isKV _ (by simp [KVOp.isKV]) σ]; exact h1) h2
  | range o => exact absurd (by rw [kvOpStep_leases_isKV _ (by simp [KVOp.isKV]) σ]; exact h1) h2
  | deleteRange o => exact absurd (by rw [kvOpStep_leases_isKV _ (by simp [KVOp.isKV]) σ]; exact h1) h2
  | txn t => exact absurd (by rw [kvOpStep_leases_isKV _ (by simp [KVOp.isKV]) σ]; exact h1) h2

/-- (#90 keepAliveOnce N) **An id an entry of operation `op` adds to the revoked ids**: the entry's revocable grant
(refused), or the lease `op` revokes. -/
theorem revokedIds_new_step (γk : KVNames) (L : List EntryModel) (e : EntryModel) (op : KVOp)
    (hT : kvLeases γk (L ++ [e]) = (kvOpStep op (kvModelSt γk L)).leases) (x : w64)
    (h1 : x ∈ logRevokedIds γk (L ++ [e])) (h2 : x ∉ logRevokedIds γk L) :
    entryRevGrantId γk.lm e = some x ∨ op = .leaseRevoke x := by
  obtain ⟨hout, h | h⟩ := logRevokedIds_new γk L e x h1 h2
  · exact Or.inl h
  · exact Or.inr (kvOpStep_ids_lost op (kvModelSt γk L) x h (by rw [← hT]; exact hout))

/-- (#90 keepAliveOnce N) The mask of a proposal's commit (the raft log's and the KV invariant's open) holds the
revoke rights' invariants (`revokeGiveK`). -/
theorem revokeGiveN_sub (i : w64) :
    (↑((nroot .@ "revokeGive") .@ i) : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvMainN := by
  intro p hp
  have h1 := nclose_subseteq (nroot .@ "revokeGive") i p hp
  have h2 := mask_ndot_ne' nroot "revokeGive" "raft_commit" (by decide) p h1
  have h3 := mask_ndot_ne' nroot "revokeGive" "server_kv" (by decide) p h1
  rw [Iris.Std.LawfulSet.mem_diff] at h3 ⊢
  exact ⟨h2, fun h => h3.2 (kvMainN_sub p h)⟩

/-- (#90 keepAliveOnce N) A key-value operation's entry, of no revocable grant, adds no revoked id. -/
theorem newRevokedOk_kvStep (γk : KVNames) (L : List EntryModel) (e : EntryModel) (op : KVOp) (σ : KVState)
    (hst : kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvOpStep op σ)
    (hag : kvModelSt γk L = σ) (hkv : op.isKV) (hng : entryRevGrantId γk.lm e = none) :
    ⊢ newRevokedOk (GF := GF) γk L e := by
  refine newRevokedOk_same γk L e hng ?_
  have h1 := congrArg KVState.leases hst
  rw [kvOpStep_leases_isKV op hkv, ← hag] at h1
  exact h1

/-- (#90 keepAliveOnce N) **A grant's entry adds its id to the revoked ones only if the KV refused it**, and then the
id was never live (`expiryEvK_of_never`, at the requested log through the entry). -/
theorem newRevokedOk_grantStep (γk : KVNames) (L : List EntryModel) (e : EntryModel) (op : KVOp)
    (h0 : mvcc.LogNoLease γk.log0)
    (hT : kvLeases γk (L ++ [e]) = (kvOpStep op (kvModelSt γk L)).leases)
    (hnr : ∀ x, op ≠ KVOp.leaseRevoke x)
    (hnd : (logRevGrantIds γk.lm (L ++ [e])).Nodup) :
    monoListLbOwn (GF := GF) γk.rlog (L ++ [e]) ⊢ newRevokedOk γk L e := by
  unfold newRevokedOk
  iintro #Hlb
  imodintro
  iintro %x %hx
  rcases revokedIds_new_step γk L e op hT x hx.1 hx.2 with hg | hr
  · have hout : x ∉ (kvLeases γk (L ++ [e])).ids := (logRevokedIds_new γk L e x hx.1 hx.2).1
    have hrev : γk.lm = .revocable := Classical.byContradiction fun hne => by
      have hf : rqRevGrantId γk.lm = fun _ => none := funext fun rq => by unfold rqRevGrantId; simp [hne]
      simp only [entryRevGrantId, hf] at hg
      split at hg
      · cases (apply.irrDecode e.data) <;> simp at hg
      · simp at hg
    have hgA : x ∈ logRevGrantIds γk.lm (L ++ [e]) := by
      rw [logRevGrantIds_snoc, hg]; simp
    have hnd' := hnd
    rw [logRevGrantIds_snoc, hg] at hnd'
    replace hnd' : (logRevGrantIds γk.lm L ++ [x]).Nodup := hnd'
    have hfresh : x ∉ logRevGrantIds γk.lm L := fun hin =>
      (List.pairwise_append.1 hnd').2.2 x hin x (List.mem_singleton_self x) rfl
    have hnever : ∀ P, P <+: L ++ [e] → x ∉ (kvLeases γk P).ids := by
      intro P hP
      by_cases hlen : P.length ≤ L.length
      · have hPL : P <+: L := List.prefix_of_prefix_length_le hP (List.prefix_append L [e]) hlen
        exact kvLeases_grant_fresh γk P h0 hrev x
          (fun h => hfresh ((hPL.filterMap (entryRevGrantId γk.lm)).subset h))
      · have hPe : P = L ++ [e] := hP.eq_of_length (by
          have := hP.length_le
          simp only [List.length_append, List.length_singleton] at this ⊢
          omega)
        rw [hPe]; exact hout
    iright
    iunfold revokedK
    iright
    iapply (expiryEvK_of_never (GF := GF) γk (L ++ [e]) x hrev hgA hnever) $$ Hlb
  · exact absurd hr (hnr x)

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
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM' := kvMainN_sub_of kvN_raftN
  -- the appended entry is no `AuthEnable` (the off permits propose plain or leased requests)
  have hae : ∀ (e : EntryModel), e.data = d → putgetKind (apply.dispatchKind rq) → γk.au = false → ∀ rq',
      apply.irrDecode e.data = some rq' → adminDispatchKind (apply.dispatchKind rq') = false :=
    fun e hed hp _ rq' h' => by
      rw [hed, hdec] at h'; cases h'; exact putgetKind_noAdmin _ hp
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
      ihave #Hw' := kvWorkOn_snoc γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        (Or.inr fun w => entryInW_of_data w e d rq hed hdec (reqInW_of_nonwrite w rq hnw))
        $$ Hw (Hecl $$ %e %hed)
      have hng : entryRevGrantId γk.lm e = none := entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
        rw [hed, hdec] at h'; cases h'
        exact plainReqL_nonGrant _ _ (plainReqL_of_plainReq γk.lm _ hplain))
      ihave HG := kvGrantDepM_snoc_keep γk L e hng (by unfold kvModelSt; rw [hent, hentL]) $$ HG
      ihave #Hn := newRevokedOk_same (GF := GF) γk L e hng hentL
      imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1) $$ Hn Heo with Heo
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
          (ttlNxEntry_nonGrant _ e d rq hed hdec (plainReqL_nonGrant _ _ (plainReqL_of_plainReq γk.lm _ hplain)))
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
      icases Hucl with ⟨-, Hcommit⟩
      isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
      have hnae : noAuthEnable γk.c0 L := noAuthEnable_of_noAdminAbove _ L (Hok.2.2.2.2.2.2.2.2.2.1 hau)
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
            (fun h => by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h)), Hag]
        unfold kvReqStep; rw [hop]
      ihave #Hw' := kvWorkOn_snoc_pin γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed) Hpin
      ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk rq (fun hk => by
        have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
      ihave HG := kvGrantDepM_snoc_off γk hau L e d rq het hed hdec (by
        show depIds γk (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) = depIds γk (kvModelSt γk L)
        rw [hst, ← Hag]
        exact depIds_isKV γk op (reqKVOp_opIsKV hop
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)) _) $$ HG Hgo
      imod Hsb with -
      ihave #Hn := newRevokedOk_kvStep (GF := GF) γk L e op σ hst Hag (reqKVOp_opIsKV hop
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide))
        (entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
          rw [hed, hdec] at h'; cases h'
          exact plainReqL_nonGrant _ _ hplain))
      imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1) $$ Hn Heo with Heo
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
          (ttlNxEntry_nonGrant _ e d rq hed hdec (plainReqL_nonGrant _ _ hplain))
      have hσ : kvModelSt γk L = σ := Hag
      imodintro
      iintro !>
      rw [hσ]
      iexact HQ

  · -- a plain write, with its client's update (persistent, or fired at most once)
    obtain ⟨hplain, hop, hshape, hQr⟩ := Hop
    subst hQr
    have hna := (plainReqL_facts _ rq hplain).2.1
    iunfold kvOpAu1 at Hau
    iunfold kvAu1 at Hau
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
      icases Hucl with ⟨-, Hcommit⟩
      isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
      have hnae : noAuthEnable γk.c0 L := noAuthEnable_of_noAdminAbove _ L (Hok.2.2.2.2.2.2.2.2.2.1 hau)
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
            (fun h => by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h)), Hag]
        unfold kvReqStep; rw [hop]
      ihave #Hw' := kvWorkOn_snoc_pin γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed) Hpin
      ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk rq (fun hk => by
        have h := (plainReqL_facts _ rq hplain).2.2; rw [hk] at h; simp [putgetKind] at h)
      ihave HG := kvGrantDepM_snoc_off γk hau L e d rq het hed hdec (by
        show depIds γk (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))) = depIds γk (kvModelSt γk L)
        rw [hst, ← Hag]
        exact depIds_isKV γk op (reqKVOp_opIsKV hop
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)) _) $$ HG Hgo
      imod Hsb with -
      ihave #Hn := newRevokedOk_kvStep (GF := GF) γk L e op σ hst Hag (reqKVOp_opIsKV hop
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide)
          (by rcases (plainReqL_facts _ rq hplain).2.2 with h' | h' | h' | h' | h' <;> rw [h'] <;> decide))
        (entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
          rw [hed, hdec] at h'; cases h'
          exact plainReqL_nonGrant _ _ hplain))
      imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1) $$ Hn Heo with Heo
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
          (ttlNxEntry_nonGrant _ e d rq hed hdec (plainReqL_nonGrant _ _ hplain))
      have hσ : kvModelSt γk L = σ := Hag
      imod kvRes_alloc γc Q σ _ $$ HQ with #HQ
      imodintro
      iintro !>
      rw [hσ]
      iexact HQ

/-- **A revocation's entry, on the auth-on chain with no `AuthEnable` committed** (`kvModelSt_snoc_revoke`'s
over the one invariant's fold; #90, ported from `lease-kvswitch`): the state kept (skipped by the claim, or of no
live lease), or stepped by the revocation of a live lease `i`. -/
theorem kvModelStOn_snoc_revoke (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (rq : apply.IRRModel) (hch : γk.ch0 = apply.alarmChain true false false)
    (h0 : γk.log0 ≠ []) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hidx : uint.Z γk.c0 < uint.Z e.index)
    (hL : noAuthEnable γk.c0 L) (hna : apply.needAdminPermission rq = false)
    (hk : apply.dispatchKind rq = .leaseRevoke) :
    kvModelSt γk (L ++ [e]) = kvModelSt γk L ∨
      ∃ i, rq.leaseRevoke = some i ∧ i ∈ (kvModelSt γk L).leases.ids ∧
        kvModelSt γk (L ++ [e]) = kvOpStep (.leaseRevoke i) (kvModelSt γk L) := by
  by_cases hs : revokeSkipped γk.c0 (kvClaim γk L) e
  · exact Or.inl (kvModelSt_snoc_skipped γk L e hs)
  have hst : kvModelSt γk (L ++ [e]) = kvReqStep rq (kvModelSt γk L) :=
    kvModelOn_snoc_granted γk L e rq hch h0 ht hd hdec hidx hna
      (fun _ => grantedAt_of_noAE γk rq L hL) hs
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
    (hd : d ≠ []) (hdec : apply.irrDecode d = some rq) (hk : apply.irrPutsLe etcdKeyMax rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id) (E : CoPset) (hE : ↑kvN ⊆ E)
    (hau : γk.au = false) (op : KVOp) (Q : KVState → IProp GF) (γc γg : GName) (τ0 : Rat)
    (hform : (grantPropOk γk.lm rq ∨ (revokePropOk γk.lm rq ∧ rq.leaseRevokeClaim = W64 0)) ∧
      rqShape γk.lm rq)
    (hop : reqKVOp rq = some op) (httl : ttlCapReq γk.lt.cap rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗
      (⌜rqRevGrantId γk.lm rq ≠ none⌝ → realTimeLbK γk τ0) -∗ grantIdOwn γk rq -∗
      grantDepOwn γk rq -∗ kvAu1 γk (kvOpStep op) Q -∗
      (∀ i : w64, ⌜op = KVOp.leaseRevoke i⌝ → revokeGiveK γk i) ={E}=∗
      srvPropAu1 γ d (fun L => iprop(kvRes γc Q (kvModelSt γk L) ∗ grantOutK γk rq τ0 γg L)) := by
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
  iintro #Hinv #Hcl #Hreg #Hτ Hgo Hdep Hau #Hgv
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
    icases Hucl with ⟨-, Hcommit⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
    have hnae : noAuthEnable γk.c0 L := noAuthEnable_of_noAdminAbove _ L (Hok.2.2.2.2.2.2.2.2.2.1 hau)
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
        (not_revokeSkipped_client hed hdec hns), Hag]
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
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)))
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec
        (reqInW_of_kind w rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
          (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
          (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide))) $$ Hw Hecl
    -- (#90 pg67, pg69) the grant's commit output
    have hme : entryRevGrantId γk.lm e = rqRevGrantId γk.lm rq := by
      unfold entryRevGrantId; rw [if_pos het, hed, hdec]; rfl
    have hT : kvLeases γk (L ++ [e]) = (kvOpStep op (kvModelSt γk L)).leases := by
      rw [show kvLeases γk (L ++ [e]) = (kvModelSt γk (L ++ [e])).leases from rfl, hst, ← Hag]; try rfl
    -- (#90 keepAliveOnce N) the ids the entry adds to the revoked ones: a refused grant's, never live
    -- (`newRevokedOk_grantStep`), or the revoked lease's, its right spent (`revokeGiveK`)
    ihave #Hlb := (show srvRLog (GF := GF) γ (L ++ [e]) ⊢ monoListLbOwn γ.raft.log (L ++ [e]) from
      monoListLbOwn_get γ.raft.log _ (L ++ [e])) $$ HL
    ihave Hnm : iprop(|={(⊤ \ ↑srvRaftN) \ ↑kvMainN}=> newRevokedOk γk L e) $$ []
    · rcases hform.1 with hgp | hrp
      · have hnr : ∀ x, op ≠ KVOp.leaseRevoke x := fun x hx => by
          subst hx; simp [reqKVOp, hgp.2.1] at hop
        imodintro
        iapply (newRevokedOk_grantStep (GF := GF) γk L e op Hok.2.2.2.2.2.1.2 hT hnr hnd)
        rw [Hok.2.2.2.2.2.2.1]
        iexact Hlb
      · obtain ⟨i, hi⟩ : ∃ i, op = KVOp.leaseRevoke i := by
          simp only [reqKVOp, hrp.1.2.1, Option.map_eq_some_iff] at hop
          obtain ⟨i, -, hi⟩ := hop
          exact ⟨i, by rw [← hi]⟩
        have hone : ∀ x, x ∈ logRevokedIds γk (L ++ [e]) → x ∉ logRevokedIds γk L → x = i := by
          intro x h1 h2
          rcases revokedIds_new_step γk L e op hT x h1 h2 with hg | hx
          · rw [hme, rqRevGrantId_of_kind _ _ (by rw [hrp.1.2.1]; decide)] at hg; cases hg
          · rw [hi] at hx; exact (KVOp.leaseRevoke.inj hx).symm
        ihave #Hg := Hgv $$ %i %hi
        iunfold revokeGiveK at Hg
        iinv Hg with >Hi Hcl2
        all_goals try exact revokeGiveN_sub i
        icases Hi with (Ht | #Hs)
        · iunfold revokeTokK at Ht
          imod (ghostMapElem_persist (GF := GF) i γk.rt (DFrac.own 1) ()) $$ Ht with #Hs
          imod Hcl2 $$ [] with -
          · inext; iright; iunfold revokeSpentK; iexact Hs
          imodintro
          iapply (newRevokedOk_one (GF := GF) γk L e i hone)
          iunfold revokedK; ileft; iunfold revokeSpentK; iexact Hs
        · imod Hcl2 $$ [] with -
          · inext; iright; iexact Hs
          imodintro
          iapply (newRevokedOk_one (GF := GF) γk L e i hone)
          iunfold revokedK; ileft; iexact Hs
    imod Hnm with #Hn
    icases Heo with ⟨Heo, Hgs⟩
    imod (eoGsInvK_snocK_grant (GF := GF) γk γ L e rq τ0 γg _ promoN_sub_main Hok.2.2.2.2.2.2.2.1
      (fun P Pr h => kvClaim_eqv γ γk P Pr h Hok.2.2.2.1) Hok.2.2.2.2.2.2.1 hme hnd
      (grant_lease_in γk L e rq op Hok.2.2.2.2.2.1.2 hop hT hme hnd hk0)
      (fun P x hrev hx => kvLeases_grant_fresh γk P Hok.2.2.2.2.2.1.2 hrev x hx)) $$ Hn Hpr Hτ HL Heo Hgs
      with ⟨HL, Heo, Hgs, #Hout⟩
    imod Hclose $$ [HL Hσ Hh HG' Heo Hgs] with -
    · inext
      iexists L ++ [e]
      rw [show kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvOpStep op σ from hst,
        admStates_snoc_noadmin γk L e rq (by rw [hed]; exact hdec) hna]
      iframe HL Hσ Hh Hw' HG' Heo Hgs
      ipureintro
      exact kvInvOn_facts_snoc γ γk L e Hok hidx'
        (commitOkOn_L _ _ _ _ L e d rq hed hdec hwp)
        (cmpEntryOk_nonCmp γk L e d _ hed hdec (writePropOk_nonCmp _ _ hwp)) (by omega)
        (fun _ rq' h' => by
          rw [hed, hdec] at h'; cases h'
          rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
        (ttlNxEntry_of_req _ e d rq hed hdec httl)
    imodintro
    iintro !>
    iframe Hout
    rw [show kvModelSt γk L = σ from Hag]
    iexact HQ

/-- **The server's expiry revocation's update at `au = false`** (ported from `lease-kvswitch` over the one
invariant; the `kvInvOff` form `kv_prop_au_expiry` deleted in S9, unused; #90, the deposited-update design's
server core, ledger 2026-12-08): a
revocation the claim skips, or of no live lease, keeps the KV state and the deposits; one of a live lease (in the
revocable mode, so among the deposits' ids) takes the lease's deposited revocation out of the deposits' invariant
(`kvDep_take`, its `▷` stripped by the proposal's credit) and fires it at the commit, told the expiry evidence the
proposal handed (`revokeEvOwn`). The entry is admitted, of a good shape, claims nothing. The result is `True`. -/
theorem kv_prop_au_expiry_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (hd : d ≠ []) (hdec : apply.irrDecode d = some rq) (hk : apply.irrPutsLe etcdKeyMax rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id) (E : CoPset) (hE : ↑kvN ⊆ E)
    (hau : γk.au = false)
    (hform : revokePropOk γk.lm rq ∧ rq.leaseRevokeClaim ≠ W64 0 ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗ revokeEvOwn γk rq ={E}=∗
      srvPropAu1 γ d (fun _ => iprop(True)) := by
  have Hdisj := kvN_raftN
  have hkk : apply.dispatchKind rq = .leaseRevoke := hform.1.2.1
  have hrev : γk.lm = .revocable := hform.1.1
  have hwp : writePropOk γk.lm rq := Or.inr (Or.inr hform.1)
  have hna := writePropOk_noAdmin γk.lm rq hwp
  have hdepE := kvDepN_sub_main (⊤ \ ↑srvRaftN) Hdisj
  iintro #Hinv #Hcl #Hreg Hev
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
    iexact Hev
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
    have hdata : e.data ≠ [] := by rw [hed]; exact hd
    have hidxe : uint.Z γk.c0 < uint.Z e.index := by
      have := Hok.2.2.2.1
      omega
    have hnae : noAuthEnable γk.c0 L := noAuthEnable_of_noAdminAbove _ L (Hok.2.2.2.2.2.2.2.2.2.1 hau)
    ihave HG := (kvGrantDepM_off γk L hau).1 $$ HG
    iunfold kvGrantDep at HG
    icases HG with ⟨HG, HD⟩
    iunfold kvDepHalf at HD
    rw [show kvStateOf (kvModel γk L) (kvLeases γk L) = kvModelSt γk L from rfl]
    -- (#90 S9) the requested log with the entry, for the commit's half of the expiry evidence
    ihave #Hlb := (show srvRLog (GF := GF) γ (L ++ [e]) ⊢ monoListLbOwn γ.raft.log (L ++ [e]) from
      monoListLbOwn_get γ.raft.log _ (L ++ [e])) $$ HL
    -- the KV state and the deposits stepped: a skipped revocation, or one of no live lease, keeps them; one of a
    -- live lease fires the lease's deposit, with the credit and the evidence its proposal handed, finished at the
    -- commit (#90 S9, `expiryEvK_of_commit`: the revocation's claim is the log's, the lease gone for good)
    have hng : entryRevGrantId γk.lm e = none := entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
      rw [hed, hdec] at h'; cases h'; rw [hkk]; decide)
    ihave Hstep : iprop(|={(⊤ \ ↑srvRaftN) \ ↑kvMainN}=>
        ghostVar γk.st (1 : Qp).half (kvModelSt γk (L ++ [e])) ∗
        ghostVar γk.dep (1 : Qp).half (depIds γk (kvModelSt γk (L ++ [e]))) ∗ newRevokedOk γk L e) $$ [Hσ HD Hev]
    · rcases kvModelStOn_snoc_revoke γk L e rq Hok.2.2.2.2.1 Hok.2.2.2.2.2.1.1 het hdata
          (by rw [hed]; exact hdec) hidxe hnae hna hkk with hst | ⟨lid, hlid, hlive, hst⟩
      · ihave #Hn := newRevokedOk_same (GF := GF) γk L e hng (congrArg KVState.leases hst)
        rw [hst]
        imodintro
        iframe Hσ HD Hn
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
        imod kvDep_take γk _ lid hin _ hdepE $$ Hdi HD Hlc with ⟨HD, Hdep⟩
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
        have hone : ∀ x, x ∈ logRevokedIds γk (L ++ [e]) → x ∉ logRevokedIds γk L → x = lid := by
          intro x h1 h2
          rcases revokedIds_new_step γk L e (.leaseRevoke lid) (congrArg KVState.leases hst) x h1 h2 with hg | hx
          · rw [hng] at hg; cases hg
          · exact (KVOp.leaseRevoke.inj hx).symm
        ihave #Hn := newRevokedOk_one (GF := GF) γk L e lid hone $$ [HGe]
        · iunfold revokedK; iright; iexact HGe
        imodintro
        iframe Hσ Hn
        rw [hst, depIds_revoke]
        iexact HD
    imod Hstep with ⟨Hσ, HD, #Hn⟩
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
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rw [hkk]; decide)))
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec
        (reqInW_of_kind w rq (by rw [hkk]; decide) (by rw [hkk]; decide) (by rw [hkk]; decide))) $$ Hw Hecl
    ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk rq (by rw [hkk]; decide)
    ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
    ihave HG' : kvGrantDepM γk (L ++ [e]) $$ [HG HD]
    · iapply (kvGrantDepM_off γk _ hau).2
      iunfold kvGrantDep
      iframe HG
      iunfold kvDepHalf
      iexact HD
    imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1) $$ Hn Heo with Heo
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
        (ttlNxEntry_nonGrant _ e d rq hed hdec (by rw [hkk]; decide))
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
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rw [hkk]; decide)))
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec (reqInW_of_nonwrite w rq hnw)) $$ Hw Hecl
    have hng : entryRevGrantId γk.lm e = none := entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
      rw [hed, hdec] at h'; cases h'
      exact plainP_nonGrant γk.lm _ (Or.inr hform.1))
    ihave HG := kvGrantDepM_snoc_keep γk L e hng (by unfold kvModelSt; rw [hent, hentL]) $$ HG
    ihave #Hn := newRevokedOk_same (GF := GF) γk L e hng hentL
    imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1) $$ Hn Heo with Heo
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
          rw [hkk]; decide)
        (ttlNxEntry_nonGrant _ e d rq hed hdec (plainP_nonGrant γk.lm _ (Or.inr hform.1)))
    imodintro
    iintro !>
    itrivial

/-- **A proposal's update at the deployment's auth setting `false`, from the one KV invariant**
(`kv_prop_au`'s): a write proposal's (`kv_prop_auW_off`), a compaction's (`kv_prop_au_cmp_on`: the
compaction form is `reqPropOkOn`'s), a client's grant or revocation (`kv_prop_au_leaseC_off`) or the
server's expiry revocation (`kv_prop_au_expiry_off`; #90, ported from `lease-kvswitch`). -/
theorem kv_prop_au_off (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) (hd : d ≠ []) (hdec : apply.irrDecode d = some rq)
    (hk : apply.irrPutsLe etcdKeyMax rq) (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE : ↑kvN ⊆ E) (hau : γk.au = false) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗
      idRegd γk.ids id -∗ reqPropOk γk rq Qr ={E}=∗ srvPropAu1 γ d Qr := by
  iintro #Hinv #Hcl #Hreg Hok
  iunfold reqPropOk at Hok
  icases Hok with (Hok | ⟨%Hc, %r, %hr, #Hr⟩ | Hgo | %Hl)
  rotate_right
  · obtain ⟨hl, hs, hQ⟩ := Hl
    subst hQ
    iapply (kv_prop_au_primary_off γ γk d rq hdec hk id γf hid E hE ⟨hl, hs⟩) $$ Hinv Hcl Hreg
  · iapply (kv_prop_auW_off γ γk d rq Qr hd hdec hk id γf hid ha E hE hau) $$ Hinv Hcl Hreg Hok
  · obtain ⟨hcp, hs, hQ⟩ := Hc
    subst hQ
    iapply (kv_prop_au_cmp_on γ γk d rq hdec hk id γf hid ha E hE r hr ⟨hcp, hs⟩)
      $$ Hinv Hcl Hreg Hr
  · iunfold reqPropOkL at Hgo
    icases Hgo with (⟨%op, %Q, %γc, %γg, %τ0, %Hg, #Hτ, Hgo, Hdep, Hau, #Hgv⟩ | ⟨%Hx, Hev⟩)
    · -- (#90) a client's grant or revocation
      obtain ⟨hg, hs, hop, hQ⟩ := Hg
      subst hQ
      iapply (kv_prop_au_leaseC_off γ γk d rq hd hdec hk id γf hid E hE hau op Q γc γg τ0
        ⟨hg.imp_left And.left, hs⟩ hop (ttlCapReq_of_leaseForm _ _ rq hg))
        $$ Hinv Hcl Hreg Hτ Hgo Hdep Hau Hgv
    · -- the server's expiry revocation
      obtain ⟨hr, hcl, hs, hQ⟩ := Hx
      subst hQ
      iapply (kv_prop_au_expiry_off γ γk d rq hd hdec hk id γf hid E hE hau ⟨hr, hcl, hs⟩)
        $$ Hinv Hcl Hreg Hev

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
  have h : (fun L => Q (kvModelSt γk L) (kvClaim γk L)) = (fun L => (fun (x : OnState) (_ : List auth.AuthState)
      (c : w64) => Q (kvStateOf x.2.1 x.2.2) c) (kvFold γk L) (admStates γk L) (kvClaim γk L)) := rfl
  rw [h]
  iapply kvOn_qinvC γ γk (fun x _ c => Q (kvStateOf x.2.1 x.2.2) c) $$ Hinv

end lemmas

end EtcdGrove
end Perennial
