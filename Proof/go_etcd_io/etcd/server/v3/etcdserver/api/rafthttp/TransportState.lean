/-
**The transport's state, from `Start`** (rafthttp stage 6d). Lean-first.
* `TrN`: the transport's names: its member, the receiver's snapshot directory, the resource its
  `Raft`'s calls borrow, and its lock's two ghost records.
* `netHttpOk` (persistent): the network's streams' registry and every member's hosts registered
  with the raft protocol (the program's start, D39a), what a transport's peers post to; and the
  program's start is over (`startOver`), so that rafthttp's timeouts are read-only.
* `trState` (persistent): a started transport: its fixed fields (`trFixed`), probers, stop rights'
  invariant, the guard of its lock, the snapshotter's directory; `trLive` with the half of `γr`
  that `AddPeer`/`AddRemote` update; `trFrozen` after the freeze (`trRemotesFrozen`); `transportTok`, a
  reader's token of its lock. (Until J8a-7, 2026-11-01, also the no-remote tokens and the opening
  flag, D22 J-T: `trNoRem`, `trNoRemOr`, `trPeersNoRem`, `trUnopened`, `trOpened`.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportInv
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotReceives__stop
public import Proof.net.http.Axioms

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

/-- **The transport's names** (stage 6d): its member `lid`, the receiver's snapshot directory
`γd`, the resource `R` its `Raft`'s calls borrow, its lock's ghost records `γs` (the maps) and
`γr` (the peers' ids, the stopped flag), and (D43 M5c) the ids `L` its remotes' budget has (until
J8a-6, 2026-11-01, four `R`s each), the only ids a remote may be started for. (Until J8a-7,
2026-11-01, also the no-remote tokens' map `γk` and the opening flag `γo`, D22 J-T.) And (2026-12-28, the
snapshot receives `Stop` waits for, `SnapReceives.lean`) the receives' tickets `γv` and stop right `γf`, and the
share `q0` of the snapshot directory `γd` (`snapDirShr`) the receives write it with: `Start` takes it, each running receive holds a share, `Stop` gives all of it back. -/
structure TrN (GF : BundledGFunctors) where
  lid : w64
  γd : GName
  R : IProp GF
  γs : GName
  γr : GName
  L : List w64
  γv : GName
  γf : GName
  q0 : Qp

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The network's HTTP side, ready for the member `lid`** (persistent): the streams' registry,
and every other member's hosts registered with the raft protocol (`pipeReg`: the program's start
reserves them, D39a), what the member's peers post to; and (2026-12-24) the program's start is over
(`startOver`): `ConnReadTimeout` and `ConnWriteTimeout`, which `main` may set at its start, are
read-only from here on (`startCell_over`). -/
def netHttpOk (γn : NetNames GF) (lid : w64) : IProp GF :=
  iprop(streamRegInv (netRh γn) ∗
    (□ ∀ pid : w64, ⌜(netRh γn).member pid ∧ pid ≠ lid⌝ -∗ pipeReg (netRh γn) pid) ∗ startOver)

instance netHttpOk_persistent (γn : NetNames GF) (lid : w64) : Persistent (netHttpOk γn lid) := by
  unfold netHttpOk; infer_instance

/-- A host a member owns is one of its peer URLs' (`netOwner_mem`, through `netRh`). -/
theorem netRh_owner_mem (γn : NetNames GF) (h : GoString) (pid : w64) (hd0 : γn.dir 0 = [])
    (ho : (netRh γn).owner h = pid) (hm : (netRh γn).member pid) :
    go!"http://" ++ h ∈ γn.dir pid := by
  rw [netRh_owner] at ho
  exact netOwner_mem γn.dir h pid hd0 ho ((netRh_member γn pid).1 hm)

/-- **The network's HTTP side from its directory** (stage 6d): the streams' registry and every host
of another member's peer URL registered with the raft protocol (the program's start reserves
each, `http.reserve`), with no member `0` (the owner the directory gives an unknown host), once the start is over. -/
theorem netHttpOk_of_dir (γn : NetNames GF) (lid : w64) (hd0 : γn.dir 0 = []) :
    inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth γn.reg 1 m) ∗
      □ (∀ (id : w64) (h : GoString), ⌜id ≠ lid ∧ go!"http://" ++ h ∈ γn.dir id⌝ -∗
        http.httpProtoAt h (raftProto (netRh γn))) ∗ startOver ⊢ netHttpOk γn lid := by
  iintro ⟨#Hreg, #Hdir, #Hover⟩
  iunfold netHttpOk
  isplitr
  · iapply streamRegInv_netRh γn $$ Hreg
  isplitl; rotate_left
  · iexact Hover
  imodintro
  iintro %pid %Hm
  iunfold pipeReg
  imodintro
  iintro %h %Ho
  have hh : go!"http://" ++ h ∈ γn.dir pid := netRh_owner_mem γn h pid hd0 Ho Hm.1
  have hp : pid ≠ lid ∧ go!"http://" ++ h ∈ γn.dir pid := ⟨Hm.2, hh⟩
  iapply Hdir $$ %pid %h %hp

/-- **A three-address network's HTTP side, reserved** (stage 6d; the examples' clusters): with every
host of the directory one of `a₁`, `a₂`, `a₃` and no member `0`, the program start's rights to listen at the three
addresses and to fix their protocols reserve each for the raft protocol: the network's HTTP side for
every member (`netHttpOk`), and for each address the right to listen at it reserved for HTTP (`httpAddrFree`, its net
protocols set to net/http's, 2026-11-24: `http.reserveAddr_at`) and its raft protocol (`httpProtoAtG`; until #84 S3,
2026-12-04, the right `httpProtoOwn`), for its member's listener (`net.Listen.specHttp`, `http.httpListenerAt`). Each
address dialed directly (`http.proxyOk`, program start's loopback literals; until 2026-12-04 the right `httpProtoFree`). -/
theorem netHttp_reserve3 (γn : NetNames GF) (a₁ a₂ a₃ : GoString) (hd0 : γn.dir 0 = [])
    (hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ γn.dir i → h = a₁ ∨ h = a₂ ∨ h = a₃) :
    ⊢ startOver -∗ inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth γn.reg 1 m) -∗
      (netAddrFree a₁ ∗ http.proxyOk a₁) -∗ (netAddrFree a₂ ∗ http.proxyOk a₂) -∗
      (netAddrFree a₃ ∗ http.proxyOk a₃) ={⊤}=∗
      (□ ∀ lid : w64, netHttpOk γn lid) ∗
        (http.httpAddrFree a₁ ∗ http.httpProtoAtG a₁ (raftProto (netRh γn))) ∗
        (http.httpAddrFree a₂ ∗ http.httpProtoAtG a₂ (raftProto (netRh γn))) ∗
        (http.httpAddrFree a₃ ∗ http.httpProtoAtG a₃ (raftProto (netRh γn))) := by
  iintro #Hover #Hreg ⟨Ha₁, Hf₁⟩ ⟨Ha₂, Hf₂⟩ ⟨Ha₃, Hf₃⟩
  imod (http.reserveAddr_at ⊤ a₁ (raftProto (netRh γn)) (raftProto_srvOk _) (raftProto_namesOnlyOk _)) $$ Ha₁ Hf₁ with ⟨#Hat₁, Ha₁, Ho₁⟩
  imod (http.reserveAddr_at ⊤ a₂ (raftProto (netRh γn)) (raftProto_srvOk _) (raftProto_namesOnlyOk _)) $$ Ha₂ Hf₂ with ⟨#Hat₂, Ha₂, Ho₂⟩
  imod (http.reserveAddr_at ⊤ a₃ (raftProto (netRh γn)) (raftProto_srvOk _) (raftProto_namesOnlyOk _)) $$ Ha₃ Hf₃ with ⟨#Hat₃, Ha₃, Ho₃⟩
  imodintro
  iframe Ha₁ Ho₁ Ha₂ Ho₂ Ha₃ Ho₃
  iintro !> %lid
  iapply netHttpOk_of_dir γn lid hd0 $$ [Hreg]
  iframe Hreg Hover
  iintro !> %i %h %Hm
  rcases hhost i h Hm.2 with rfl | rfl | rfl
  · iexact Hat₁
  · iexact Hat₂
  · iexact Hat₃

/-- **The network's HTTP side of a one-member network** (stage 6d): no other member, so nothing to
register but the streams' registry; once the start is over. -/
theorem netHttpOk_single (γn : NetNames GF) (lid : w64)
    (hone : ∀ f, γn.dir f ≠ [] → f = lid) :
    inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth γn.reg 1 m) ∗ startOver ⊢
      netHttpOk γn lid := by
  iintro ⟨#Hreg, #Hover⟩
  iunfold netHttpOk
  isplitr
  · iapply streamRegInv_netRh γn $$ Hreg
  isplitl; rotate_left
  · iexact Hover
  imodintro
  iintro %pid %Hm
  exact absurd (hone pid Hm.1) Hm.2

/-- **The transport's snapshot receives** (persistent): their tracker, and its `stop` with the right to stop. -/
def trRecvOk (t : Loc) (c : TrN GF) : IProp GF :=
  iprop(snapRecvOk (t.[rafthttp.Transport, go!"snapReceives"]) c.γv c.γf (snapDirShr c.γd) c.q0 ∗
    □ {{ recvStop c.γf }}
        (App (Val (t.[rafthttp.Transport, go!"snapReceives"] @!!
          go.GoType.PointerType rafthttp.snapshotReceives.ty @!! go!"stop")) (Val #()))
      {{ RET #(); snapDirShr c.γd c.q0 }})

instance trRecvOk_persistent (t : Loc) (c : TrN GF) : Persistent (trRecvOk t c) := by
  unfold trRecvOk; infer_instance

/-- **A started transport `t` of the network `γn`, with the names `c`** (persistent). -/
def trState (γn : NetNames GF) (t : Loc) (c : TrN GF) : IProp GF :=
  iprop(trFixed (netRh γn) t c.lid c.γd c.R ∗ trProbers t ∗ trStopInv (netRh γn) c.R c.γs c.L ∗
    sync.isRWMutexGuard (t.[rafthttp.Transport, go!"mu"])
      (trLockP (netRh γn) t c.lid c.γd c.R c.γs c.γr) ∗ trRecvOk t c ∗
    ∃ (ss : Loc) (sd : GoString) (Rm : w64 → IProp GF), t.[rafthttp.Transport, go!"Snapshotter"] ↦□ ss ∗
      snap.isSnapshotter ss sd ∗ snapDirInvH sd c.γd γn.N.img Rm)

instance trState_persistent (γn : NetNames GF) (t : Loc) (c : TrN GF) :
    Persistent (trState γn t c) := by
  unfold trState; infer_instance

/-- **A live transport** (exclusive): started, not stopped, its peers' ids `rs` (`trIds`);
`AddPeer`, `RemovePeer` and `RemoveAllPeers` update it, `Stop` (`Stop_live`) consumes it, with the right to stop the
snapshot receives. -/
def trLive (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds) : IProp GF :=
  iprop(trState γn t c ∗ ghostVar c.γr (1 : Qp).half (rs, false) ∗ recvStop c.γf)

/-- **A frozen transport** (persistent): started, no more `AddPeer`/`RemovePeer` from its owner,
the peers' ids `rs` for good. -/
def trFrozen (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds) : IProp GF :=
  iprop(trState γn t c ∗ trRemotesFrozen c.γr rs)

instance trFrozen_persistent (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds) :
    Persistent (trFrozen γn t c rs) := by
  unfold trFrozen; infer_instance

/-- **A reader's token of the transport's lock** (exclusive): what `Send`, `Get`, `CutPeer` and
`MendPeer` take; with it a snapshot receive's ticket (the handler's, for a running receive). -/
def transportTok (γn : NetNames GF) (t : Loc) (c : TrN GF) : IProp GF :=
  iprop(trReadTok (netRh γn) t c.lid c.γd c.R c.γs c.γr ∗ recvTick c.γv)

/-- **The freeze**: a live transport given up for good, with the stop token (D43 M5e) and the right to
stop the snapshot receives. -/
theorem trLive_freeze (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds) (E : CoPset) :
    ⊢ trLive γn t c rs ={E}=∗ trFrozen γn t c rs ∗ trFrozenTok c.γr rs ∗ recvStop c.γf := by
  iintro Hl
  iunfold trLive at Hl
  icases Hl with ⟨#Hst, Hg, Hstop⟩
  icases (ghostVar_split_half (GF := GF) c.γr (1 : Qp).half (rs, false)).1 $$ Hg with ⟨Hg, Htk⟩
  imod inv_alloc trRemN E iprop(∃ sb : Bool, ghostVar (GF := GF) c.γr (1 : Qp).half.half (rs, sb) ∗
      (if sb then ghostVar (GF := GF) c.γr (1 : Qp).half.half (rs, sb) else iprop(True)))
    $$ [Hg] with #Hi
  · inext; iexists false; iframe; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  imodintro
  iunfold trFrozen
  iframe Hst
  isplitr
  · iunfold trRemotesFrozen
    iexact Hi
  iunfold trFrozenTok
  iframe

/-- The lock's reader tokens, each with a snapshot receive's ticket, are the transport's (`n` kept abstract: the kernel would unfold a
literal count). -/
theorem trToks_mk (γn : NetNames GF) (t : Loc) (lid : w64) (γd : GName) (R : IProp GF)
    (γs γr : GName) (L : List w64) (γv γf : GName) (q0 : Qp) (n : Nat) :
    ([∗list] _x ∈ List.replicate n (), sync.ownRWMutex (t.[rafthttp.Transport, go!"mu"])
      (trLockP (netRh γn) t lid γd R γs γr)) ∗ ownToks γv n ⊢
      [∗list] _x ∈ List.replicate n (), transportTok γn t ⟨lid, γd, R, γs, γr, L, γv, γf, q0⟩ := by
  induction n with
  | zero => iintro -; simp only [List.replicate_zero]; iapply BigSepL.bigSepL_nil.2; itrivial
  | succ n ih =>
    simp only [List.replicate_succ]
    iintro ⟨H, Ht⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    icases ownToks_add_1 n 1 γv $$ [Ht] with ⟨Ht1, Ht⟩
    · rw [Nat.add_comm 1 n]; iexact Ht
    iapply BigSepL.bigSepL_cons.2
    isplitl [H1 Ht1]
    · unfold transportTok trReadTok recvTick
      iframe
    iapply ih
    iframe

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **`t.Start()`** on a transport the caller owns whole (`NewServer`'s literal, its mutex fresh),
its logger and stats set, of a member `tv.ID` of the network `γn` (with peer URLs), its URLs'
slice read-only, its `Raft` the member's (`netRaftOk`, borrowing `R`), its snapshotter and
directory, the network's HTTP side ready, the ids `L` a remote may be started for (D43 M5c), and
(J8a-6, 2026-11-01; until then four `R`s for each id of `L`) the pool of `R`s its peers' receiving
goroutines borrow from (`raftPool`): an error, or the transport live with no peer or remote yet, and
all its lock's reader tokens. It takes the share `q0` of the snapshot directory, which its snapshot receives write; `Stop` gives it back. The error satisfies `Er` (`Spec/errors/ErrOf.lean`; p2-su-err). -/
theorem rafthttp.Transport.Start_fullErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop)
    (hNSRT : rafthttp.newStreamRoundTripper.specErrT T Er (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.specErrT T Er (GF := GF) (hG := hG))
    (hNewProber : probing.NewProber.spec (GF := GF) (hG := hG))
    (hEvery : rate.Every.spec (GF := GF) (hG := hG))
    (hRecvStop : rafthttp.snapshotReceives.stop.spec (GF := GF) (hG := hG))
    (γn : NetNames GF) (t : Loc) (tv : rafthttp.Transport) (R : IProp GF) (γd : GName)
    (Rm : w64 → IProp GF) (sd : GoString) (uvs : List net.url.URL) (L : List w64) (q0 : Qp) (HT : T tv.TLSInfo') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
        t ↦ tv ∗
        zapLoggerOk tv.Logger' ∗
        ⌜tv.ServerStats' ≠ null ∧ tv.LeaderStats' ≠ null ∧
          tv.mu' = zero_val _root_.Perennial.sync.RWMutex ∧
          tv.snapReceives' = zero_val rafthttp.snapshotReceives ∧ γn.dir tv.ID' ≠ [] ∧ L.Nodup ∧
        trURLsOk (netRh γn) tv.ID' uvs ∧ transport.tlsEmpty tv.TLSInfo'⌝ ∗
        tv.URLs' ↦*□ uvs ∗ □ netRaftOk γn tv.ID' γd R tv.Raft' ∗
        snap.isSnapshotter tv.Snapshotter' sd ∗
        snapDirInvH sd γd γn.N.img Rm ∗ netHttpOk γn tv.ID' ∗
        v2stats.isLeaderStats tv.LeaderStats' ∗ v2stats.lsFollowers tv.LeaderStats' 1 ∗
        v2stats.isServerStats tv.ServerStats' ∗
        raftPool R ∗ snapDirShr γd q0 }}
      (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"Start")) (Val #()))
    {{ (err : GoInterface), RET #err;
        Er err ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ c : TrN GF, ⌜c.lid = tv.ID' ∧ c.γd = γd ∧ c.R = R ∧ c.L = L ∧ c.q0 = q0⌝ ∗
          trLive γn t c [] ∗
          [∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), transportTok γn t c }} := by
  wp_start_folded as ⟨Ht, #Hlgz, %Hpre, #Huvs, #Hraft, #Hss, #Hdir, #Hnet, #Hlsi, Hlsf, #HssI, #HrPool, HSh⟩
  ihave #HShs := snapDirShr_recvLaw (GF := GF) γd
  iStructNamed Ht
  obtain ⟨Hssnn, Hlsnn, Hmu0, Hsr0, Hmem, HLnd, Hturls, Htls⟩ := Hpre
  iunfold netHttpOk at Hnet
  icases Hnet with ⟨#Hreg, #Hpreg, #Hover⟩
  iapply wp_fupd
  wp_apply (rafthttp.Transport.Start_coreErr Er T hNSRT hNRT hNewProber hEvery (raftHttpNet (netRh γn)) t
      tv.TLSInfo' tv.DialTimeout' (DFrac.own 1) (DFrac.own 1) tv.streamRt' tv.pipelineRt'
      tv.pipelineProber' tv.streamProber' tv.peers' tv.remotes' tv.DialRetryFrequency' Htls HT)
    $$ [TLSInfo DialTimeout streamRt pipelineRt peers remotes pipelineProber streamProber
      DialRetryFrequency]
    as %err ⟨TLSInfo, DialTimeout, Hres⟩
  · iframe; iexact Hover
  icases Hres with (⟨He, -⟩ | ⟨%Heq, %srt, %prt, %pp, %sp, %pm, %rm, %drf, Hsrt, #Hsrtok, Hprt,
    #Hprtok, Hpm, Hpmm, Hrm, Hrmm, Hpp, #Hppok, Hsp, #Hspok, Hdrf⟩)
  · imodintro
    iapply HΦ
    ileft; iexact He
  subst Heq
  ihave %Hpmnn := ownMap_not_nil pm _ _ $$ Hpmm
  ihave %Hrmnn := ownMap_not_nil rm _ _ $$ Hrmm
  -- the ghost records and the stop rights' invariant
  imod ghostVar_alloc ((pm, rm, (∅ : GMap w64 GoInterface), (∅ : GMap w64 Loc), ([] : List w64))
    : trRec) with ⟨%γs, Hgs⟩
  icases (ghostVar_split_half γs 1 _).1 $$ Hgs with ⟨Hgs1, Hgs2⟩
  imod ghostVar_alloc ((([] : List w64) : trIds), false) with ⟨%γr, Hgr⟩
  icases (ghostVar_split_half γr 1 _).1 $$ Hgr with ⟨Hgr1, Hgr2⟩
  imod (inv_alloc trStopN ⊤ iprop(∃ (pm' rm' : Loc) (PM : GMap w64 GoInterface)
      (RM : GMap w64 Loc) (T : List w64),
      ghostVar γs (1 : Qp).half ((pm', rm', PM, RM, T) : trRec) ∗
      ([∗map] id ↦ pi ∈ PM, ∃ p : Loc,
        ⌜pi = interface.mkOk (go.GoType.PointerType rafthttp.peer.ty) #p⌝ ∗
          peerStop (netRh γn) id R p) ∗
      ([∗map] id ↦ g ∈ RM, remoteStop (netRh γn) id R g) ∗ ⌜(∀ id ∈ T, id ∈ L) ∧ L.Nodup⌝))
    $$ [Hgs2] with #Hstop
  · inext
    iexists pm, rm, ∅, ∅, []
    iframe Hgs2
    isplitr
    · iapply BigSepM.bigSepM_empty.2; itrivial
    isplitr
    · iapply BigSepM.bigSepM_empty.2; itrivial
    ipureintro; exact ⟨fun _ h => by simp at h, HLnd⟩
  -- the lock
  rw [Hmu0]
  ipersist LeaderStats
  imod sync.init_RWMutex (trLockP (netRh γn) t tv.ID' γd R γs γr) (E := ⊤)
    (t.[rafthttp.Transport, go!"mu"]) $$ [Hpm Hrm Hpmm Hrmm Hgs1 Hgr1 Hlsf] mu with Htoks
  · inext
    iunfold trLockP
    iexists pm, rm, ∅, ∅, [], ([] : List w64), false
    iframe Hpm Hrm Hgs1 Hgr1
    isplitl [Hpmm]
    · iunfold mapOrNil; iright; iexact Hpmm
    isplitl [Hrmm]
    · iunfold mapOrNil; iright; iexact Hrmm
    isplitr
    · ipureintro
      refine ⟨fun _ => ⟨Hpmnn, Hrmnn⟩, fun _ id => by simp, fun _ id => by simp⟩
    isplitr
    · imodintro; iunfold peersOk; iapply BigSepM.bigSepM_empty.2; itrivial
    isplitr
    · imodintro; iunfold remotesOk; iapply BigSepM.bigSepM_empty.2; itrivial
    iunfold trStats
    iexists tv.LeaderStats'
    iframe; iframe #
  ihave ⟨Htoks, #Hgd⟩ := sync.ownRWMutex_slots_guard _ _ $$ Htoks
  -- the snapshot receives' tracker, their tickets
  rw [Hsr0]
  imod recvTicks_alloc (GF := GF) with ⟨%γv, Hall, Htks⟩
  imod snapRecvOk_init _ γv (snapDirShr γd) q0 $$ snapReceives Hall HShs HSh with ⟨%γf, #Hrecv, Hrstop⟩
  -- the fixed fields
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨-, -, -, -, #HSP, -⟩
  ipersist Logger; ipersist ID; ipersist URLs; ipersist ClusterID; ipersist Raft
  ipersist ErrorC; ipersist Hsrt; ipersist Hprt; ipersist Hdrf
  ipersist ServerStats; ipersist Hpp; ipersist Hsp; ipersist Snapshotter
  imodintro
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iexists ⟨tv.ID', γd, R, γs, γr, L, γv, γf, q0⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  isplitl [Hgr2 Hrstop]
  · iunfold trLive
    iframe Hgr2 Hrstop
    iunfold trState
    simp only
    isplitr
    · iunfold trFixed
      iexists tv.Logger', tv.LeaderStats', tv.ServerStats', tv.URLs', uvs, tv.ClusterID', tv.Raft',
        tv.ErrorC', srt, prt, drf, pp, sp
      simp only [netRh]
      iframe #
      ipureintro; exact ⟨Hlsnn, Hssnn, Hmem, Hturls⟩
    isplitr
    · iunfold trProbers
      iexists pp, sp
      iframe #
    isplitr
    · iunfold trStopInv; iexact Hstop
    isplitr
    · iexact Hgd
    isplitr
    · iunfold trRecvOk
      simp only
      iframe Hrecv
      iintro !> %Φ' !> Hrs HΦ'
      wp_apply hRecvStop _ γv γf (snapDirShr γd) q0 $$ [$Hrs] as Hs
      · iframe #
      iapply HΦ' $$ Hs
    iframe #
  iapply trToks_mk
  iframe Htoks
  iunfold recvTicks at Htks
  iexact Htks

end proof

end EtcdGrove
end Perennial
