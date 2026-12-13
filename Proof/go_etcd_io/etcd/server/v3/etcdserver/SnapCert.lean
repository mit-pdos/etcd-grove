/-
**Certifying the server's snapshot** (2026-10-31, the snapshot track, #9:
`notes/snapshot-sorries-plan.md`). `EtcdServer.snapshot` creates a raft snapshot of the applied
prefix (`CreateSnapshot(ep.appliedi, ep.confState, nil)`), which `CreateSnapshot.spec` takes valid
(`J.SV`, `snapshotValid`). As kv's `kv_snap_make`: the applied prefix is committed (`srvRLogLb`), its
membership the voters' (`srv_confAt_simple`, D3), `ep.confState` reports them (`epCsCfg`), so the
snapshot is recorded in the cluster's registry (`snapshotCert_make`, in `srvClusterOk`'s invariant)
and valid (`snapshotCert_valid`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Spec.go_etcd_io.raft.v3.MemoryStorage__CreateSnapshot
public import Proof.go_etcd_io.raft.v3.ConfchangeApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootApplyCC

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

theorem srvClusterN_snapsN : (↑srvClusterN : CoPset) ⊆ ⊤ \ ↑srvSnapsN :=
  fun x h => mask_ndot_ne' nroot "raft_commit" "server_snaps" (by decide) x (srvClusterN_sub x h)

section cert
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- (I-N, I-R; member-start lead 17, C2) **The applied members' ids at a non-empty committed log are a snapshot's
membership**: after the committed log `A` (not empty) from the generation's `k0` recovered boot members, the applied
members' ids (`srvMemIds`) are not empty, among the voters, and the voters once the log covers the boot log
(`srvMemIds_rlog`: the first `max k0 |pre ++ A|` boot voters). What `srv_snap_cert_lb` takes of the membership the
apply thread's snapshot reports (`epCsCfg`). -/
theorem srvMemIds_snapOk (γ : ServerRaftNames) (k0 : Nat) (A : List EntryModel) (hA : A ≠ []) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ A ⊢
      |={⊤}=> ⌜srvMemIds (W64 0) γ.raft.boot k0 (γ.pre ++ A) ≠ ∅ ∧
        srvMemIds (W64 0) γ.raft.boot k0 (γ.pre ++ A) ⊆ γ.raft.cfg ∧
        (γ.raft.boot.length ≤ (γ.pre ++ A).length →
          srvMemIds (W64 0) γ.raft.boot k0 (γ.pre ++ A) = γ.raft.cfg)⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hi := Hinv
  iunfold srvRaftLogInv at Hi
  icases Hi with ⟨-, -, -, -, -, -, %Hv⟩
  obtain ⟨hne, -, hbo, -⟩ := Hv
  imod srvMemIds_rlog γ k0 A $$ [$Hinv $HA] with %h
  obtain ⟨hS, hbv, -⟩ := h
  imodintro; ipureintro
  rw [hS, hbv]
  have hpos : 0 < (γ.pre ++ A).length := by
    rw [List.length_append]; have := List.length_pos_iff.mpr hA; omega
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    obtain ⟨p, ps, hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨m', hm'⟩ : ∃ m', max k0 (γ.pre ++ A).length = m' + 1 := ⟨max k0 (γ.pre ++ A).length - 1, by omega⟩
    have : p ∈ GMap.listToSet (γ.raft.vs.take (max k0 (γ.pre ++ A).length)) := by
      rw [GMap.elem_of_list_to_set, hm', hp, List.take_succ_cons]; exact List.mem_cons_self ..
    rw [h0] at this
    exact GMap.not_elem_of_empty p this
  · refine (GMap.elem_of_subseteq _ _).2 fun x hx => ?_
    unfold SrvRaft.cfg
    rw [GMap.elem_of_list_to_set] at hx ⊢
    exact List.mem_of_mem_take hx
  · intro hb
    rw [List.take_of_length_le (by rw [← hbo.1]; omega)]
    rfl

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- (I-N; member-start lead 17, C2) **`ep.confState` at a positive applied index reports a snapshot's membership**:
`epCsCfg` at `ai > 0` reports the simple membership of ids `V` not empty, among the voters, and the voters once the
first `ai` entries cover the boot log (`srvMemIds_snapOk` at its committed log, at least `ai` long): what
`srv_snap_cert` and `srv_merged_sent` take of the apply thread's conf state. -/
theorem epCsCfg_snapOk (γr : ReadNames) (k0 : Nat) (ai : w64) (cs : Loc) (hai : 0 < uint.Z ai) :
    srvRaftLogInv (GF := GF) γr.raft ∗ epCsCfg γr k0 ai cs ⊢
      |={⊤}=> ∃ V : GSet w64, epCsIs cs (Membership.simple V) ∗
        ⌜V ≠ ∅ ∧ V ⊆ γr.raft.raft.cfg ∧
          (γr.raft.raft.boot.length ≤ γr.raft.pre.length + uint.nat ai → V = γr.raft.raft.cfg)⌝ := by
  iintro ⟨#Hinv, #Hecs⟩
  iunfold epCsCfg at Hecs
  icases Hecs with ⟨%A2, #HA2, %HA2l, #Hc⟩
  have hA2ne : A2 ≠ [] := by
    intro h; subst h; simp only [List.length_nil] at HA2l; omega
  imod srvMemIds_snapOk γr.raft k0 A2 hA2ne $$ [Hinv HA2] with %hVs
  · iframe Hinv HA2
  obtain ⟨hV, hsub, hfull⟩ := hVs
  imodintro
  iexists srvMemIds (W64 0) γr.raft.raft.boot k0 (γr.raft.pre ++ A2)
  iframe Hc
  ipureintro
  refine ⟨hV, hsub, fun h => hfull ?_⟩
  simp only [List.length_append]
  have := uint_nat_eq ai
  omega

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- (I-N; member-start lead 18) **`ep.confState` after a non-empty committed log reports a certifiable membership at its
end**: `epCsAt` at `L` (committed) gives `epCsSnap` at `|L|` (`srvMemIds_snapOk`). What the replay window's boot
configuration (`epReplayCfg`) is made of at a restart (`applyResR_start`), without the voters. -/
theorem epCsAt_snap (γs : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (cs : Loc) :
    srvRaftLogInv (GF := GF) γs ∗ srvRLogLb γs L ∗ epCsAt γs k0 L cs ⊢
      |={⊤}=> (⌜L = []⌝ ∨ epCsSnap γs L.length cs) := by
  iintro ⟨#Hinv, #HL, #Hat⟩
  iunfold epCsAt at Hat
  icases Hat with (%h | #H)
  · imodintro; ileft; ipureintro; exact h
  · by_cases hL : L = []
    · imodintro; ileft; ipureintro; exact hL
    imod srvMemIds_snapOk γs k0 L hL $$ [Hinv HL] with %hV
    · iframe Hinv HL
    imodintro; iright
    iunfold epCsSnap
    iexists srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ L)
    iframe H
    ipureintro
    exact ⟨hV.1, hV.2.1, fun h => hV.2.2 (by simp only [List.length_append]; exact h)⟩

/-- **A snapshot at `ai` of term `at'` of a committed log, certified** (walcu, 2026-12-12; factored out of
`srv_snap_cert` for C12's arm B, whose snapshot is at the backend's consistent index): a committed log `l`, `ai` long,
ending at `at'`, at a conf state `c` of a simple membership of ids `V` -- not empty, among the voters, the voters once
`l` covers the boot log (C2, member-start lead 17: the applied members inside the boot batch at a restart,
`srvMemIds_snapOk`) -- is registered in the cluster's registry (a fancy update; `snapshotCert_make_boot` at the
voters' membership, which `confAt` records at every index, `srv_confAt_simple`). -/
theorem srv_snap_cert_lb (γ : ServerRaftNames) (l : List LogEntry) (ai at' : w64) (c : ConfStateM)
    (V : GSet w64) (h61 : uint.Z ai < 2 ^ 61) (hsz : GMap.size γ.raft.cfg < 2 ^ 61)
    (hl : l.length = uint.nat ai) (hlt : Option.map LogEntry.term l.getLast? = some at')
    (hV : V ≠ ∅) (hsub : V ⊆ γ.raft.cfg) (hfull : γ.raft.boot.length ≤ l.length → V = γ.raft.cfg)
    (hcs : confStateIs c (Membership.simple V)) :
    letI := srvStor (GF := GF) γ.raft
    srvRaftLogInv (GF := GF) γ ∗ isCommittedLogLb γ.raft.cl l ⊢
      |={⊤}=> snapshotCert γ.raft.cl srvClusterN
          (snapTrip (memSnapMade ai at' c []) (memSnapMade ai at' c []).Metadata'.ConfState'.lists) := by
  letI := srvStor (GF := GF) γ.raft
  iintro ⟨#Hinv, #Hl⟩
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, -, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -, -, -, -, #Hreg, -, -, %Hbl, -⟩
  imod (srv_confAt_simple γ l l.length (Nat.le_refl _) ⊤ (by simp) (by simp)) $$ [Hinv Hl] with #Ha
  · iframe Hinv Hl
  ihave %Hr := confAt_restorable γ.raft.cl _ _ $$ Ha
  have hids : ∀ T : GSet w64, (Membership.simple T).ids = T := fun T => by
    apply GMap.set_eq; intro x
    simp [Membership.ids, Membership.simple, GMap.elem_of_union, GMap.not_elem_of_empty]
  have h0 : W64 0 ∉ V := fun h => Hr.1 (by rw [hids]; exact (GMap.elem_of_subseteq _ _).1 hsub _ h)
  have hszV : GMap.size V < 2 ^ 61 := Nat.lt_of_le_of_lt (GMap.subseteq_size hsub) hsz
  have Hv : (Membership.simple V).Valid := Membership.simple_valid V hV h0 (by omega)
  have Hok0 := Membership.Valid.snapListsOk (t := at') (i := ai) (d := []) Hv hcs (by rw [hids]; exact h0)
    (fun k hk => by simp [Membership.simple, GMap.not_elem_of_empty] at hk) (by rw [hids]; exact hszV) h61
  have hal : c.AutoLeave' = (Membership.simple V).autoLeave := hcs.2.2.2.2
  have Hok : SnapListsOk ⟨⟨at', ai⟩, c.lists, c.AutoLeave', []⟩ := by rw [hal]; exact Hok0
  have Hcs' : γ.raft.cl.bootLen ≤ l.length → confStateIs c (Membership.simple γ.raft.cfg) := fun h => by
    rw [← hfull (by rw [← Hbl]; exact h)]; exact hcs
  -- registered in the cluster's registry
  iinv Hreg with >Hb Hclose
  all_goals first | exact (fun _ _ => CoPset.mem_full) | skip
  ihave Hb := srvSnapsReg_elim _ $$ Hb
  icases Hb with ⟨%S, Hown, %HSd⟩
  imod snapshotCert_make_boot γ.raft.cl srvClusterN (⊤ \ ↑srvSnapsN) l ai at' []
      (Membership.simple γ.raft.cfg) c S srvClusterN_snapsN hl hlt Hok Hcs'
    $$ Hc Hl Ha Hown with ⟨Hown, #Hcert⟩
  imod Hclose $$ [Hown] with -
  · inext
    iapply srvSnapsReg_insert _ S ⟨l.length, Membership.simple γ.raft.cfg, []⟩ HSd rfl
    iexact Hown
  imodintro
  simp only [snapTrip, snapId, memSnapMade]
  iexact Hcert

/-- **The server's snapshot at the applied index `ai` of term `at'`, certified** (see the file
header): of the applied prefix `A` (committed, `ai` long, ending at `at'`), at the conf state `c`
of the voters: registered in the cluster's registry (a fancy update), with the committed log it is
of (`srvLE γr.raft A`, `ai` long, ending at `at'`). (2026-10-31, S1: split out of `srv_snap_make`
for `applyAll`'s merged snapshot, whose message takes the certificate, `sentMsg_replaceSnapshot`.) -/
theorem srv_snap_cert (γr : ReadNames) (A : List EntryModel) (ai at' : w64) (c : ConfStateM)
    (hpos : 0 < uint.Z ai) (h61 : uint.Z ai < 2 ^ 61) (hsz : GMap.size γr.raft.raft.cfg < 2 ^ 61)
    (hlen : uint.Z ai = A.length) (hlast : lastTermIs A at')
    (V : GSet w64) (hV : V ≠ ∅) (hsub : V ⊆ γr.raft.raft.cfg)
    (hfull : γr.raft.raft.boot.length ≤ (γr.raft.pre ++ A).length → V = γr.raft.raft.cfg)
    (hcs : confStateIs c (Membership.simple V)) :
    letI := srvStor (GF := GF) γr.raft.raft
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft A ⊢
      |={⊤}=> snapshotCert γr.raft.raft.cl srvClusterN
          (snapTrip (memSnapMade ai at' c []) (memSnapMade ai at' c []).Metadata'.ConfState'.lists) ∗
        isCommittedLogLb γr.raft.raft.cl (srvLE γr.raft A) ∗
        ⌜(srvLE γr.raft A).length = uint.nat ai ∧
          Option.map LogEntry.term (srvLE γr.raft A).getLast? = some at'⌝ := by
  letI := srvStor (GF := GF) γr.raft.raft
  iintro ⟨#Hinv, #Hlb⟩
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, -, -, -, %Hpre, -⟩
  iunfold srvRLogLb at Hlb
  icases Hlb with ⟨#Hl, -⟩
  -- the committed prefix, `ai` long, its last term `at'`
  have hl : (srvLE γr.raft A).length = uint.nat ai := by
    simp only [srvLE, Hpre, List.nil_append, List.length_map]
    have := uint_nat_eq ai
    omega
  have hne : A ≠ [] := by
    intro h; subst h; simp only [List.length_nil] at hlen; omega
  have hlt : Option.map LogEntry.term (srvLE γr.raft A).getLast? = some at' := by
    rcases hlast with h | h
    · exact absurd h hne
    simp only [srvLE, Hpre, List.nil_append, List.getLast?_map, Option.map_map]
    rw [← h]
    rfl
  imod (srv_snap_cert_lb γr.raft (srvLE γr.raft A) ai at' c V h61 hsz hl hlt hV hsub
      (fun h => hfull (by simpa only [srvLE, List.length_map] using h)) hcs) $$ [Hinv Hl] with #Hcert
  · iframe Hinv Hl
  imodintro
  iframe Hcert Hl
  ipureintro; exact ⟨hl, hlt⟩

/-- **The server's snapshot at the applied index `ai` of term `at'`, valid** (see the file
header): certified (`srv_snap_cert`), so valid (`snapshotCert_valid`). -/
theorem srv_snap_make (γr : ReadNames) (A : List EntryModel) (ai at' : w64) (c : ConfStateM)
    (hpos : 0 < uint.Z ai) (h61 : uint.Z ai < 2 ^ 61) (hsz : GMap.size γr.raft.raft.cfg < 2 ^ 61)
    (hlen : uint.Z ai = A.length) (hlast : lastTermIs A at')
    (V : GSet w64) (hV : V ≠ ∅) (hsub : V ⊆ γr.raft.raft.cfg)
    (hfull : γr.raft.raft.boot.length ≤ (γr.raft.pre ++ A).length → V = γr.raft.raft.cfg)
    (hcs : confStateIs c (Membership.simple V)) :
    letI := srvStor (GF := GF) γr.raft.raft
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft A ⊢
      |={⊤}=> snapshotValid γr.raft.raft.cl (memSnapMade ai at' c []) := by
  letI := srvStor (GF := GF) γr.raft.raft
  iintro ⟨#Hinv, #Hlb⟩
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, -, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -, -, -, -, -, -⟩
  imod (srv_snap_cert γr A ai at' c hpos h61 hsz hlen hlast V hV hsub hfull hcs) $$ [Hinv Hlb] with ⟨#Hcert, -, -⟩
  · iframe Hinv Hlb
  imodintro
  iapply snapshotCert_valid γr.raft.raft.cl srvClusterN (memSnapMade ai at' c []) hpos h61
  iframe Hc Hcert

/-- **The merged snapshot's message, sent** (2026-10-31, S1: `applyAll`'s `msgSnapC` branch): a
`MsgSnap` the node `sid` sent, of term `st.msg.Term'` committed through `ct`, with raft's
snapshot `sv` replaced by the server's at the applied index `ai` (`srv_snap_cert`), at least `sv`'s
index (from the snapshot's origin and the applying Ready) and at most `ct` (`sentMsg_replaceSnapshot`). -/
theorem srv_merged_sent (γr : ReadNames) (A : List EntryModel) (ai at' : w64) (c : ConfStateM)
    (sid ct : w64) (st : MsgSt) (sv : SnapshotM)
    (hpos : 0 < uint.Z ai) (h61 : uint.Z ai < 2 ^ 61) (hsz : GMap.size γr.raft.raft.cfg < 2 ^ 61)
    (hlen : uint.Z ai = A.length) (hlast : lastTermIs A at')
    (V : GSet w64) (hV : V ≠ ∅) (hsub : V ⊆ γr.raft.raft.cfg)
    (hfull : γr.raft.raft.boot.length ≤ (γr.raft.pre ++ A).length → V = γr.raft.raft.cfg)
    (hcs : confStateIs c (Membership.simple V))
    (hty : st.msg.Type' = MsgSnap) (hsv : st.snap = some sv)
    (hle : uint.Z sv.Metadata'.Index' ≤ uint.Z ai) (hct : uint.Z ai ≤ uint.Z ct) :
    letI := srvStor (GF := GF) γr.raft.raft
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft A ∗
      sentMsg γr.raft.raft.cl srvClusterN sid st ∗
      committedAtTerm γr.raft.raft.cl srvClusterN st.msg.Term' ct ⊢
      |={⊤}=> sentMsg γr.raft.raft.cl srvClusterN sid
        { st with snap := some (memSnapMade ai at' c []) } := by
  letI := srvStor (GF := GF) γr.raft.raft
  iintro ⟨#Hinv, #Hlb, Hs, Hct⟩
  imod (srv_snap_cert γr A ai at' c hpos h61 hsz hlen hlast V hV hsub hfull hcs) $$ [Hinv Hlb]
    with ⟨#Hcert, #Hl, %Hlf⟩
  · iframe Hinv Hlb
  iapply (sentMsg_replaceSnapshot γr.raft.raft.cl srvClusterN sid st sv (memSnapMade ai at' c [])
    ct (srvLE γr.raft A) ⊤ (fun _ _ => CoPset.mem_full) hty hsv hle hct Hlf.1 Hlf.2)
    $$ Hs Hct Hl Hcert

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- **`CreateSnapshot(ai, ep.confState, nil)` by the apply thread** (`EtcdServer.snapshot`'s): the
snapshot certified first (`srv_snap_make`), `CreateSnapshot.spec` at the node's justifications
(`memStorJ`, `srvSnapStor`'s `memStorInv`); afterwards the stored snapshot past `ai`, and the
snapshot, owned, of the applied members' conf state (`epCsCfg`: C2, member-start lead 17; until then the voters'),
or `ErrSnapOutOfDate`. -/
theorem wp_srv_createSnapshot
    (hCS : MemoryStorage.CreateSnapshot.spec (GF := GF) (hG := hG))
    (ms : Loc) (γs : MemStorNames) (γr : ReadNames) (nk : GName) (ai at' : w64) (cs : Loc) (eood : GoInterface)
    (k0 : Nat) (hpos : 0 < uint.Z ai) (hsz : GMap.size γr.raft.raft.cfg < 2 ^ 61) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ srvSnapStor ms γs γr nk ai at' ∗
        epCsCfg γr k0 ai cs ∗ srvFrozenTerm γs ai at' ∗ memSnapLb γs 0 ∗
        globalAddr ErrSnapOutOfDate ↦□ eood }}
      (App (App (App (Val (ms @!! go.GoType.PointerType MemoryStorage.ty @!! go!"CreateSnapshot"))
        (Val #ai)) (Val #cs)) (Val #slice.nil))
    {{ (snap : Loc) (err : GoInterface), RET (PairV #snap #err); memSnapLb γs (uint.nat ai) ∗
        ((⌜err = interface.nil⌝ ∗ ∃ (c : ConfStateM) (V : GSet w64),
            -- (C2, member-start lead 17) the applied members' (`epCsCfg`): not empty, among the voters
            ⌜confStateIs c (Membership.simple V) ∧ V ≠ ∅ ∧ V ⊆ γr.raft.raft.cfg⌝ ∗
            ownSnapV snap (DFrac.own 1) (memSnapMade ai at' c []) ∗
            -- (R2d, Q14 (a)) its certificate, for the WAL record's (`rnDur_ownSnap_au`)
            snapshotValid γr.raft.raft.cl (memSnapMade ai at' c [])) ∨
         ⌜snap = null ∧ err = eood⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hstor, #Hecs, #Hft, #Hlb0, #Heood⟩ HΦ
  iunfold srvSnapStor at Hstor
  icases Hstor with ⟨#Hmsi, #HappliedAt, Hdl, #Hrli, ⟨%A, #HA, %HAp⟩⟩
  imod epCsCfg_snapOk γr k0 ai cs hpos $$ [Hrli Hecs] with ⟨%V, #Hecs, %hVs⟩
  · iframe Hrli Hecs
  obtain ⟨hV, hsub, hfull'⟩ := hVs
  iunfold epCsIs at Hecs
  icases Hecs with ⟨%c, #Hc, %Hcs⟩
  have hfull : γr.raft.raft.boot.length ≤ (γr.raft.pre ++ A).length → V = γr.raft.raft.cfg := fun h =>
    hfull' (by simp only [List.length_append] at h; have := HAp.1; have := uint_nat_eq ai; omega)
  iunfold srvFrozenTerm at Hft
  icases Hft with (%H0 | ⟨%e, #He, %Hterm⟩)
  · exfalso; have := uint_nat_eq ai; omega
  subst Hterm
  ihave %Hb := memLog_bound γs (uint.nat ai) DFrac.discard [e] $$ He
  have h61 : uint.Z ai < 2 ^ 61 := by
    rcases Hb with h | h
    · cases h
    · have := uint_nat_eq ai; simp only [List.length_singleton] at h; omega
  imod (srv_snap_make γr A ai e.Term' c hpos h61 hsz HAp.1 HAp.2 V hV hsub hfull Hcs) $$ [Hrli HA] with #HSV
  · iframe Hrli HA
  letI : MemStorReg GF := ⟨γr.raft.raft.reg⟩
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  -- (2026-11-02, the lean merge) `CreateSnapshot` attached (mode `none`, durability stage I-5)
  iunfold srvCreateMem at Hmsi
  icases Hmsi with ⟨%pin, %boot, #Hminv⟩
  iunfold memStorInvT at Hminv
  ihave #Horigin : srvStoredOrigin γr.raft.raft.cl γr.cursor pin boot (memSnapMade ai e.Term' c []) $$ []
  · iunfold srvStoredOrigin
    iright; ileft
    iExactEq HappliedAt; rfl
  wp_apply hCS ms γs (memStorJT γr.raft.raft.cl nk (srvStoredOrigin γr.raft.raft.cl γr.cursor pin boot)) none ai e cs DFrac.discard c slice.nil [] eood
    $$ [Hnil Hdl] as %snap %err ⟨-, #Hlb, Hres⟩
  · rw [memStorAt_none]
    simp only [memStorJT, memStorJ]
    iframe Hnil Hdl
    iframe #
  iapply HΦ
  iframe Hlb
  icases Hres with (⟨%Herr, Hsn, -⟩ | ⟨%Herr, -⟩)
  · ileft
    isplitr
    · ipureintro; exact Herr
    iexists c, V
    iframe Hsn HSV
    ipureintro; exact ⟨Hcs, hV, hsub⟩
  · iright
    ipureintro; exact Herr

end cert

end EtcdGrove
end Perennial
