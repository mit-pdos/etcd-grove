/-
**`Transport.AddPeer` and `AddRemote`, over the transport's lock** (rafthttp stage 6c; their axioms'
statements are restated over these in 6d). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportInv
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.startPeer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.startRemote
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLs
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v2stats.LeaderStats__Follower
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Strings
public import Proof.github_com.mit_pdos.etcd_grove.FirstCallee

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

/-- The parsed URLs of a member's URL strings are its: plain, owned by it. -/
theorem peerURL_of_parsed (Rh : RaftHttp GF) (pid : w64) (ss : List GoString)
    (Hown : ∀ h, go!"http://" ++ h ∈ ss → Rh.owner h = pid) (u : net.url.URL)
    (Hu : ∃ s ∈ ss, types.parsedPeerURL s u) : peerURL Rh pid u := by
  obtain ⟨s, hs, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11, h12⟩ := Hu
  subst h12
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11⟩, Hown _ hs⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **`t.AddPeer(id, us)`** on a live transport (its half of `γr`, not stopped) with the write
lock's guard, of `id`'s URL strings (non-empty, plain, owned by `id`): it returns, the peer of `id`
started and added (with its stop right) unless there was one. (Until J8a-6, 2026-11-01, with eight
`R`s; the peer's goroutines now borrow from the transport's pool, `trFixed`'s `raftPool`.) -/
theorem rafthttp.Transport.AddPeer_core
    (hNewURLs : types.NewURLs.spec (GF := GF) (hG := hG))
    (hFollower : v2stats.LeaderStats.Follower.spec (GF := GF) (hG := hG))
    (hStartPeer : rafthttp.startPeer.spec (GF := GF) (hG := hG))
    (hProber : rafthttp.addPeerToProber.directSpec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hIDStringPtr : types.ID.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hZStrings : zap.Strings.spec (GF := GF) (hG := hG))
    (Rh : RaftHttp GF) (t : Loc) (lid : w64) (γd : GName) (R : IProp GF) (γs γr : GName)
    (L : List w64) (rs : trIds) (id : w64) (us : GoSlice) (dq : DFrac)
    (ss : List GoString)
    (Hne : ss ≠ []) (Hpl : ∀ s ∈ ss, types.plainPeerURL s)
    (Hown : ∀ h, go!"http://" ++ h ∈ ss → Rh.owner h = id) (Hself : lid ≠ id)
    (Hpm : Rh.member id) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
        trFixed Rh t lid γd R ∗ trProbers t ∗ trStopInv Rh R γs L ∗
        sync.isRWMutexGuard (t.[rafthttp.Transport, go!"mu"]) (trLockP Rh t lid γd R γs γr) ∗
        ghostVar γr (1 : Qp).half (rs, false) ∗ us ↦*{dq} ss }}
      (App (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"AddPeer")) (Val #id))
        (Val #us))
    {{ RET #(); ghostVar γr (1 : Qp).half (rs ++ [id], false) ∗ us ↦*{dq} ss }} := by
  wp_start as ⟨#Htr, #Hprb, #Hst, #Hgd, Hlive, Hus⟩
  ihave #Htr' := Htr
  iunfold trFixed at Htr'
  icases Htr' with ⟨%lg, %ls, %ss0, %turls, %tuvs, %cid, %r, %ec, %srt, %prt, %drf, %ppr, %spr,
    #Hlg, #Hlgz, #Hlid, #HtURLs, #Htuvs, #Hcid, #Hr, #Hraft, #Hec, #Hsrt, #Hsrtok, #Hprt, #Hprtok,
    #Hdrf, #Hls, %Hlsnn, #Hss, %Hssnn, #HssI, #Hppr, #Hspr, #Hreg, #Hpreg, #HPfx, %HmemU, #HrPool⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgz
  ihave #Hlgo := zapLoggerOk_orNil _ $$ Hlgz
  obtain ⟨Hmem, Hturls⟩ := HmemU
  -- (#94 N batch, 2026-12-15) the probers `Start` set, which `addPeerToProber` takes
  iunfold trProbers at Hprb
  icases Hprb with ⟨%ppr', %spr', #Hppr', #Hppok, #Hspr', #Hspok, #Hcodec⟩
  ihave %Hppeq := typedPointsto_agree_wand _ _ _ _ _ $$ Hppr Hppr'
  ihave %Hspeq := typedPointsto_agree_wand _ _ _ _ _ $$ Hspr Hspr'
  subst Hppeq Hspeq
  have Hidu : ∀ i : w64, utf8Valid (types.idStr i) := fun i => utf8Valid_of_ascii _ (types.idStr_ascii i)
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [] as ⟨Hwl, HP⟩
  · iframe #
  iunfold trLockP at HP
  icases HP with ⟨%pm, %rm, %PM, %RM, %T, %rs', %sb, Hp, Hr, Hpm, Hrm, Hg, Hgr, %Hrs, #Hpo, #Hro,
    Hts⟩
  ihave %Hag := ghostVar_agree γr _ _ _ _ $$ Hlive Hgr
  cases Hag
  obtain ⟨Hnn, Hcov, HT⟩ := Hrs
  obtain ⟨Hpmnn, Hrmnn⟩ := Hnn rfl
  imod ghostVar_update_halves (rs ++ [id], false) γr _ _ $$ Hlive Hgr with ⟨Hlive, Hgr⟩
  (try wp_auto)
  rw [_root_.decide_eq_false (show ¬ pm = map.nil from Hpmnn)]
  (try wp_auto)
  wp_apply wp_lookup2_mapOrNil _ pm _ PM id $$ [Hpm] as Hpm
  · iframe Hpm
  (try wp_auto)
  cases hp : PM !! id with
  | some pi =>
    -- a known peer: nothing
    simp only [Option.getD_some, Option.isSome_some, _root_.decide_true]
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hwl Hp Hr Hpm Hrm Hg Hgr Hts]
    · iframe #; iframe Hwl
      inext
      iunfold trLockP; iexists pm, rm, PM, RM, T, rs ++ [id], false; iframe; iframe #
      ipureintro
      refine ⟨fun _ => ⟨Hpmnn, Hrmnn⟩, fun hr k => ?_, HT⟩
      rw [List.mem_append, List.mem_singleton]
      by_cases hk : k = id
      · subst hk; simp [hp]
      · simp only [hk, _root_.or_false]; exact Hcov hr k
    (try wp_auto)
    iapply HΦ; iframe
  | none =>
  simp only [Option.getD_none, Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
  (try wp_auto)
  haveI : go.NotInterface go.uint64 := ⟨by unfold go.uint64; trivial⟩
  ihave #Htyp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_apply hNewURLs us dq ss Hne Hpl $$ [Hus] as %urls %uvs ⟨Hus, Hurls, %Huvs⟩
  · iframe
  ipersist Hurls
  (try wp_auto)
  ihave #Hv2 : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v2stats $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hIDStringPtr as %ids -
  iunfold trStats at Hts
  icases Hts with ⟨%ls', #Hls', #Hlsi, Hlsf⟩
  ihave %Hlseq := typedPointsto_agree_wand _ _ _ _ _ $$ Hls Hls'
  subst Hlseq
  wp_apply hFollower ls ids $$ [Hlsf] as %fs ⟨%Hfs, #Hfsok, Hlsf⟩
  · iframe; iframe #
  ihave Hts : trStats t 1 $$ [Hlsf]
  · iunfold trStats; iexists ls; iframe; iframe #
  (try wp_auto)
  have Hune : uvs ≠ [] := by
    intro h; rw [h] at Huvs; exact Hne (List.length_eq_zero_iff.1 Huvs.1.symm)
  wp_apply hStartPeer Rh t lid γd R urls uvs id fs Hune
      (fun u hu => peerURL_of_parsed Rh id ss Hown u (Huvs.2 u hu)) Hfs Hmem Hself Hpm $$ []
    as %pp ⟨#Hpok, Hpstop⟩
  · iframe; iframe #
  (try wp_auto)
  iunfold mapOrNil at Hpm
  icases Hpm with (⟨%Hpn, -⟩ | Hpm)
  · exact absurd Hpn Hpmnn
  wp_apply wp_mapInsert $$ [Hpm] as Hpm
  · iframe Hpm
  imod trStop_add_peer Rh R γs L pm rm PM RM T id pp hp $$ Hst Hg Hpstop with Hg
  (try wp_auto)
  -- the probers, the log
  ihave #Hprobe : (□ ∀ s, ⌜s ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF),
      ⌜s = go!"http://" ++ a⌝ ∗ http.httpProtoAt a P : IProp GF) $$ []
  · imodintro
    iintro %s %hs
    obtain ⟨a, rfl⟩ : ∃ a, s = go!"http://" ++ a := by
      obtain ⟨a, ha⟩ := List.isPrefixOf_iff_prefix.1 (Hpl s hs).1
      exact ⟨a, ha.symm⟩
    iexists a, raftProto Rh
    isplitr
    · ipureintro; rfl
    ihave #Hrg := Hpreg $$ %id %(And.intro Hpm (Ne.symm Hself))
    iunfold pipeReg at Hrg
    iapply Hrg $$ %a
    ipureintro; exact Hown a hs
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%vrtt, #Hrtt, %Hrttl⟩, -⟩
  repeat' (first_callee
    | "String" => (wp_apply hIDStringPtr as %_ %Hids; subst Hids)
    | "rafthttp.addPeerToProber" => (wp_apply (hProber _ _ _ _ _ _ _ _ Hne Hpl (Hidu _) Hrttl) $$ [Hus] as Hus; (iframe Hus; try iframe #))
    | "zap.String" => (wp_apply hZString as %_ -)
    | "zap.Strings" => (wp_apply hZStrings _ us as %_ -)
    | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field); isplitr; (ipureintro; rfl);
       iintro %_ ⟨-, -⟩)
    | "Info" => (wp_apply hInfo lg _ _ $$ []; (iframe #))
    | (wp_if_destruct; (try (exfalso; exact Hlgnn rfl)))
    | wp_auto)
  -- the deferred unlock: the peer in the map, its facts
  iunfold peersOk at Hpo
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hwl Hp Hr Hpm Hrm Hg Hgr Hts]
  · iframe #; iframe Hwl
    inext
    iunfold trLockP
    iexists pm, rm, _, RM, T, rs ++ [id], false
    iframe Hp Hr Hrm Hg Hgr Hts
    isplitl [Hpm]
    · iunfold mapOrNil; iright; iexact Hpm
    isplitr
    · ipureintro
      refine ⟨fun _ => ⟨Hpmnn, Hrmnn⟩, fun hr k => ?_, HT⟩
      rw [List.mem_append, List.mem_singleton]
      by_cases hk' : k = id
      · subst hk'; simp
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk')]
        simp only [hk', _root_.or_false]; exact Hcov hr k
    isplitr
    · imodintro
      iunfold peersOk
      iapply (BigSepM.bigSepM_insert hp).2
      iframe Hpo
      iexists pp; iframe Hpok; ipureintro; rfl
    iframe #
  (try wp_auto)
  iapply HΦ; iframe

set_option hygiene false in
/-- `AddRemote`'s early returns: the write lock given back unchanged. -/
local macro "ar_return" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hwl Hp Hr Hpm Hrm Hg Hgr Hts]
  · iframe #; iframe Hwl
    inext
    iunfold trLockP; iexists pm, rm, PM, RM, T, rs', sb; iframe; iframe #
    ipureintro; exact Hrs
  (try wp_auto)
  iapply HΦ; iframe))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **`t.AddRemote(id, us)`** by any holder of the write lock's guard (D43 M5c: no owner's right;
the handlers' `addRemoteFromRequest` calls it on every request), of `id`'s URL strings
(non-empty, plain, owned by `id`), `id` another member, one of the ids `L` the remotes' budget
has: it returns, the remote of `id` started and added (with its stop right) unless the transport is
stopped or `id` is a peer or a remote already. -/
theorem rafthttp.Transport.AddRemote_core
    (hNewURLs : types.NewURLs.spec (GF := GF) (hG := hG))
    (hStartRemote : rafthttp.startRemote.spec (GF := GF) (hG := hG))
    (hIDStringPtr : types.ID.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hZStrings : zap.Strings.spec (GF := GF) (hG := hG))
    (Rh : RaftHttp GF) (t : Loc) (lid : w64) (γd : GName) (R : IProp GF) (γs γr : GName)
    (L : List w64) (id : w64) (us : GoSlice) (dq : DFrac) (ss : List GoString)
    (Hne : ss ≠ []) (Hpl : ∀ s ∈ ss, types.plainPeerURL s)
    (Hown : ∀ h, go!"http://" ++ h ∈ ss → Rh.owner h = id) (Hself : lid ≠ id)
    (Hpm : Rh.member id) (HL : id ∈ L) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
        trFixed Rh t lid γd R ∗ trStopInv Rh R γs L ∗
        sync.isRWMutexGuard (t.[rafthttp.Transport, go!"mu"]) (trLockP Rh t lid γd R γs γr) ∗
        us ↦*{dq} ss }}
      (App (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"AddRemote"))
        (Val #id)) (Val #us))
    {{ RET #(); us ↦*{dq} ss }} := by
  wp_start as ⟨#Htr, #Hst, #Hgd, Hus⟩
  ihave #Htr' := Htr
  iunfold trFixed at Htr'
  icases Htr' with ⟨%lg, %ls, %ss0, %turls, %tuvs, %cid, %r, %ec, %srt, %prt, %drf, %ppr, %spr,
    #Hlg, #Hlgz, #Hlid, #HtURLs, #Htuvs, #Hcid, #Hr, #Hraft, #Hec, #Hsrt, #Hsrtok, #Hprt, #Hprtok,
    #Hdrf, #Hls, %Hlsnn, #Hss, %Hssnn, #HssI, #Hppr, #Hspr, #Hreg, #Hpreg, #HPfx, %HmemU, #HrPool⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgz
  ihave #Hlgo := zapLoggerOk_orNil _ $$ Hlgz
  obtain ⟨Hmem, Hturls⟩ := HmemU
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [] as ⟨Hwl, HP⟩
  · iframe #
  iunfold trLockP at HP
  icases HP with ⟨%pm, %rm, %PM, %RM, %T, %rs', %sb, Hp, Hr, Hpm, Hrm, Hg, Hgr, %Hrs, #Hpo, #Hro,
    Hts⟩
  (try wp_auto)
  by_cases hrm : rm = map.nil
  · rw [_root_.decide_eq_true hrm]
    ar_return
  rw [_root_.decide_eq_false hrm]
  (try wp_auto)
  wp_apply wp_lookup2_mapOrNil _ pm _ PM id $$ [Hpm] as Hpm
  · iframe Hpm
  (try wp_auto)
  cases hp : PM !! id with
  | some pi =>
    simp only [Option.isSome_some, _root_.decide_true]
    ar_return
  | none =>
  simp only [Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
  (try wp_auto)
  wp_apply wp_lookup2_mapOrNil _ rm _ RM id $$ [Hrm] as Hrm
  · iframe Hrm
  (try wp_auto)
  cases hr : RM !! id with
  | some g =>
    simp only [Option.isSome_some, _root_.decide_true]
    ar_return
  | none =>
  simp only [Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
  obtain ⟨Hnn, Hcov, HT⟩ := Hrs
  (try wp_auto)
  -- the remote, among `L`
  imod trStop_pool_take Rh R γs L pm rm PM RM T id HL $$ Hst Hg with Hg
  ihave #Htyp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_apply hNewURLs us dq ss Hne Hpl $$ [Hus] as %urls %uvs ⟨Hus, Hurls, %Huvs⟩
  · iframe
  ipersist Hurls
  (try wp_auto)
  have Hune : uvs ≠ [] := by
    intro h; rw [h] at Huvs; exact Hne (List.length_eq_zero_iff.1 Huvs.1.symm)
  wp_apply hStartRemote Rh t lid γd R urls uvs id Hune
      (fun u hu => peerURL_of_parsed Rh id ss Hown u (Huvs.2 u hu)) Hmem Hself Hpm $$ []
    as %g ⟨#Hgok, Hgstop⟩
  · iframe; iframe #
  (try wp_auto)
  iunfold mapOrNil at Hrm
  icases Hrm with (⟨%Hrn, -⟩ | Hrm)
  · exact absurd Hrn hrm
  wp_apply wp_mapInsert $$ [Hrm] as Hrm
  · iframe Hrm
  imod trStop_add_remote Rh R γs L pm rm PM RM (id :: T) id g hr $$ Hst Hg Hgstop with Hg
  (try wp_auto)
  repeat' (first_callee
    | "String" => (wp_apply hIDStringPtr as %_ -)
    | "zap.String" => (wp_apply hZString as %_ -)
    | "zap.Strings" => (wp_apply hZStrings _ us as %_ -)
    | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field); isplitr; (ipureintro; rfl);
       iintro %_ ⟨-, -⟩)
    | "Info" => (wp_apply hInfo lg _ _ $$ []; (iframe #))
    | (wp_if_destruct; (try (exfalso; exact Hlgnn rfl)))
    | wp_auto)
  iunfold remotesOk at Hro
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hwl Hp Hr Hpm Hrm Hg Hgr Hts]
  · iframe #; iframe Hwl
    inext
    iunfold trLockP
    iexists pm, rm, PM, _, id :: T, rs', sb
    iframe Hp Hr Hpm Hg Hgr Hts
    isplitl [Hrm]
    · iunfold mapOrNil; iright; iexact Hrm
    isplitr
    · ipureintro
      refine ⟨Hnn, Hcov, fun _ k => ?_⟩
      by_cases hk' : k = id
      · subst hk'; simp
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk'), HT hrm k]
        simp [hk']
    isplitr
    · iframe #
    imodintro
    iunfold remotesOk
    iapply (BigSepM.bigSepM_insert hr).2
    iframe Hro
    iexact Hgok
  (try wp_auto)
  iapply HΦ; iframe

set_option hygiene false in
/-- `AddRemote`'s early returns after the freeze: the write lock given back unchanged. -/
local macro "arf_return" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hwl Hp Hr Hpm Hrm Hg Hgr Hts]
  · iframe #; iframe Hwl
    inext
    iunfold trLockP; iexists pm, rm, PM, RM, T, rs', sb; iframe; iframe #
    ipureintro; exact Hrs
  (try wp_auto)
  iapply HΦ; iframe))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **`t.AddRemote(id, us)` after the freeze** (stage 6d; the handlers' `AddRemote`, from
`addRemoteFromRequest` and the stream handler) of a frozen peer id (`id ∈ rs`): it
returns at once, the transport stopped (`remotes` `nil`) or `id` a peer (the lock's coverage of
`rs.2`). -/
theorem rafthttp.Transport.AddRemote_frozen
    (Rh : RaftHttp GF) (t : Loc) (lid : w64) (γd : GName) (R : IProp GF) (γs γr : GName)
    (rs : trIds) (id : w64) (us : GoSlice) (dq : DFrac) (ss : List GoString) (Hid : id ∈ rs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
        sync.isRWMutexGuard (t.[rafthttp.Transport, go!"mu"]) (trLockP Rh t lid γd R γs γr) ∗
        trRemotesFrozen γr rs ∗ us ↦*{dq} ss }}
      (App (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"AddRemote"))
        (Val #id)) (Val #us))
    {{ RET #(); us ↦*{dq} ss }} := by
  wp_start as ⟨#Hgd, #Hfr, Hus⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [] as ⟨Hwl, HP⟩
  · iframe #
  iunfold trLockP at HP
  icases HP with ⟨%pm, %rm, %PM, %RM, %T, %rs', %sb, Hp, Hr, Hpm, Hrm, Hg, Hgr, %Hrs, #Hpo, #Hro,
    Hts⟩
  imod trRemotes_agree γr rs rs' sb _ $$ Hfr Hgr with ⟨Hgr, %Heq⟩
  rw [← Heq] at Hid
  (try wp_auto)
  by_cases hrm : rm = map.nil
  · rw [_root_.decide_eq_true hrm]
    arf_return
  rw [_root_.decide_eq_false hrm]
  (try wp_auto)
  wp_apply wp_lookup2_mapOrNil _ pm _ PM id $$ [Hpm] as Hpm
  · iframe Hpm
  (try wp_auto)
  have hsome := (Hrs.2.1 hrm id).1 Hid
  cases hp : PM !! id with
  | none => rw [hp] at hsome; exact absurd hsome (by simp)
  | some pi =>
    simp only [Option.isSome_some, _root_.decide_true]
    arf_return

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **`t.AddPeer(id, us)` of a current peer, not stopped** (D43 M5e, 2026-10-26, the user's (B) and
`AddPeer_known`): with a share of `γr` at the peers' ids `rs` and "not stopped" (the live
transport's half, or the frozen transport's stop token), of an id among them, it returns at once
(Go's known-peer check: `t.peers` not `nil`, `id` in it), nothing changed. -/
theorem rafthttp.Transport.AddPeer_known_core
    (Rh : RaftHttp GF) (t : Loc) (lid : w64) (γd : GName) (R : IProp GF) (γs γr : GName)
    (rs : trIds) (q : Qp) (id : w64) (us : GoSlice) (Hid : id ∈ rs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
        sync.isRWMutexGuard (t.[rafthttp.Transport, go!"mu"]) (trLockP Rh t lid γd R γs γr) ∗
        ghostVar γr q (rs, false) }}
      (App (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"AddPeer")) (Val #id))
        (Val #us))
    {{ RET #(); ghostVar γr q (rs, false) }} := by
  wp_start as ⟨#Hgd, Hlive⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [] as ⟨Hwl, HP⟩
  · iframe #
  iunfold trLockP at HP
  icases HP with ⟨%pm, %rm, %PM, %RM, %T, %rs', %sb, Hp, Hr, Hpm, Hrm, Hg, Hgr, %Hrs, #Hpo, #Hro,
    Hts⟩
  ihave %Hag := ghostVar_agree γr _ _ _ _ $$ Hlive Hgr
  cases Hag
  obtain ⟨Hnn, Hcov, HT⟩ := Hrs
  obtain ⟨Hpmnn, Hrmnn⟩ := Hnn rfl
  (try wp_auto)
  rw [_root_.decide_eq_false (show ¬ pm = map.nil from Hpmnn)]
  (try wp_auto)
  wp_apply wp_lookup2_mapOrNil _ pm _ PM id $$ [Hpm] as Hpm
  · iframe Hpm
  (try wp_auto)
  have hsome := (Hcov Hrmnn id).1 Hid
  cases hp : PM !! id with
  | none => rw [hp] at hsome; exact absurd hsome (by simp)
  | some pi =>
    simp only [Option.getD_some, Option.isSome_some, _root_.decide_true]
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hwl Hp Hr Hpm Hrm Hg Hgr Hts]
    · iframe #; iframe Hwl
      inext
      iunfold trLockP; iexists pm, rm, PM, RM, T, rs, false; iframe; iframe #
      ipureintro; exact ⟨fun _ => ⟨Hpmnn, Hrmnn⟩, Hcov, HT⟩
    (try wp_auto)
    iapply HΦ; iframe

end proof

end EtcdGrove
end Perennial
