/-
**What `NewServer` is proved over: `bootstrap`'s result and the names-only constructors'
contracts** (the server-construction unit's stage N0, 2026-10-16; D13b, D13d,
`notes/decisions.md`). Lean-first (no Rocq counterpart). Unit N1's file: the contracts here are
used by `NewServer`'s proof alone (unit N2 does not read them), and N1 refines them.

* **`bootstrap`'s contract** (`bootstrapContract`, D13b) is a premise of `NewServer.spec`, a triple
  in its precondition, not an axiom. Its raft configuration is `raftConfig`'s (`bootstrap.go:572`)
  (`CheckQuorum: true` and `PreVote` as `cfg` sets it, both covered by the raft start result since
  2026-10-17; until then `NewServer.spec` required `cfg.PreVote` off). On success the bootstrapped record carries `bootOk`:
  - the records `NewServer` reads (`b`, `b.storage`, `b.storage.backend`, `b.storage.wal`,
    `b.cluster`, `b.raft`) and (D22 S-i) the snapshotter `b.ss` (`snap.isSnapshotter`);
  - `b.raft` with `NodeStartSpec`'s premises on it (the raft config valid, `CheckQuorum`/
    `PreVote` either way, the fresh registered `MemoryStorage`, the peers and the bootstrap log, the
    `InitialState` closure, `Marshal` at the peers' conf changes) and the cluster's
    `IsIDRemoved` contract;
  - the cluster (`isRaftCluster`, its id, this node's id, the remote members, read-only; its
    `Version()` monotone, `clusterVersionMono`, D17);
  - the consistent index at `0` (`isCI`, `ciOwner` of the backend, the applying index at `0`)
    and the apply protocol's names and invariant (`consInv`, the apply thread's half at the start:
    the backend's batch lock's resource names them, so they exist before the backend; the
    protocol's allocation is `consInv_alloc`, `InvApply.lean`: since S7f its registry holds the boot
    backend's physical names, `batchLockInv`'s `applyRegd`), the boot data's meta keys at the
    protocol's initial `γA.m0` (`Hm0`, which a restart keeps) and a fresh file's `Meta` empty
    (`HmEmpty`, so `γA.m0 = (0, 0)`; 2026-11-01, "bootOk's boot metadata");
  - the backend of the real instance `d` with the server's hooks (`server_kv_backend_hooks`'s
    premises but the post-lock hook's, which `NewServer` sets: the hook's half, its open fraction,
    the write budget);
  - (until R-D1, 2026-11-04, also `b.Close()` returning, the error paths' deferred close: now
    `bootstrappedServer.Close.spec`, which takes the backend's whole open token).
* **The transport** (rafthttp stage 6d, 2026-10-24): rafthttp's own predicates (`trLive`,
  `trFrozen`, `transportTok`, `TransportState.lean`); the raft loop's key to its `Send` (`srvTrKey`,
  exchanged for a reader's token of the transport, `netTransport_of_key`); `isRNTransport` for
  every environment whose messages carry the bundle (`isRNTransport_of_net`). (From D21 M2 to
  stage 6d the opaque `transportLive`, `transportStarted` and `transportRemotes` of the
  names-only transport.)
* The pending constructors' contracts (`lease.NewLessor`, `auth.NewTokenProvider`,
  `auth.NewAuthStore`, `v3compactor.New`, `rafthttp.Transport.Start`/`AddRemote`/`AddPeer`,
  `v3alarm.NewAlarmStore`) are their `Spec/` files, listed `?` in the server's link: hypotheses
  of `NewServer`'s linked result until N1 settles them (then axioms at the trust boundary).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.config.LeaseWindow
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPair
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.HooksBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.HooksLoeb
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Snapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportState
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportFull
public import Perennial.Ghost.GhostMap
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import Proof.go_etcd_io.etcd.server.v3.config.UrlsSorted
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerUrls
public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Code.net.http
public import Proof.unicode.utf8.Valid
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RaftNodeApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCfgApi
public import Proof.go_etcd_io.etcd.server.v3.storage.WalDir
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayoutFits
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs
public import Spec.os.OpenFileTruncS
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section restartDirs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

-- (AR-10 graceful rows, 2026-12-03) moved here from `InvCrashImage.lean`: `bootOk` and `bootOkR` carry
-- `srvRestartDirs`
/-- (bootstrap restart S5, 2026-12-03, the coordinator's decision: `notes/bootstrap-restart-s5.md`, Packet)
**An existing directory `d` of a restarting member, its probe name `.touch` in any state**: `d` (shorter than
`2^60` bytes), the file system's invariants (the above-root one included), a spine to `d` and its call permission at
some fractions, and the claim on its name `.touch` whole, which names nothing or a regular file with any contents,
given whole (`trFile i False`: what a crash between an earlier `IsDirWriteable`'s `WriteFile` and `Remove` leaves).
What `TouchDirAll(d)` takes (`fileutil.TouchDirAll.spec` (`.dir`)) and, on success, gives back with `.touch` naming
nothing. (A `.touch` directory is not covered: nothing creates one.) -/
def bootFs.restartDir (d : GoString) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (J : Fs.Ino) (dq : DFrac) (hJ : Fs.NamesH) (qc : Qp),
    ⌜d.length < 2 ^ 60⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d dq J ∗
    Fs.osCallPerm (Fs.callKey R d) qc ∗ Fs.osNames J (.only [go!".touch"]) (DFrac.own 1) hJ ∗
    (⌜hJ.cur !! go!".touch" = none⌝ ∨
      ∃ i, ⌜hJ.cur !! go!".touch" = some (.file i)⌝ ∗ trFile i False))

/-- (bootstrap restart S5, 2026-12-03, the coordinator's decision) **The data and member directories of a restarting
member** (`bootFs.restartDir` of each): what `bootstrap`'s two `TouchDirAll`s (`bootstrap.go`, `cfg.DataDir` and
`cfg.MemberDir()`) take. A crash may leave either's `.touch` behind, so neither requires it absent. -/
def srvRestartDirs (dd : GoString) : IProp GF :=
  iprop(bootFs.restartDir dd ∗ bootFs.restartDir (path.joinModel [dd, go!"member"]))

/-- (hNS H3, 2026-12-07) **`bootFs.restartDir` at the fraction `q0` of the claim on `.touch`**: a first start's
crash-mode `bootstrap` gives code half of the data directory's claims (`bootOkK`'s crash-mode `HrDirs`), the keep slot's
data row keeping the other half. `bootFs.restartDir` is `q0 = 1` (`bootFs.restartDir_Q`, `rfl`). -/
def bootFs.restartDirQ (d : GoString) (q0 : Qp) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (J : Fs.Ino) (dq : DFrac) (hJ : Fs.NamesH) (qc : Qp),
    ⌜d.length < 2 ^ 60⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d dq J ∗
    Fs.osCallPerm (Fs.callKey R d) qc ∗ Fs.osNames J (.only [go!".touch"]) (DFrac.own q0) hJ ∗
    (⌜hJ.cur !! go!".touch" = none⌝ ∨
      ∃ i, ⌜hJ.cur !! go!".touch" = some (.file i)⌝ ∗ trFile i False))

theorem bootFs.restartDir_Q (d : GoString) : bootFs.restartDir (GF := GF) d = bootFs.restartDirQ d 1 := rfl

/-- (hNS H3) **`srvRestartDirs` at the fraction `q0`** (`bootFs.restartDirQ` of each); `srvRestartDirs` is `q0 = 1`
(`srvRestartDirs_Q`, `rfl`). -/
def srvRestartDirsQ (dd : GoString) (q0 : Qp) : IProp GF :=
  iprop(bootFs.restartDirQ dd q0 ∗ bootFs.restartDirQ (path.joinModel [dd, go!"member"]) q0)

theorem srvRestartDirs_Q (dd : GoString) : srvRestartDirs (GF := GF) dd = srvRestartDirsQ dd 1 := rfl

/-- (hNS H7, T3, 2026-12-08; coordinator-E #84 7503642509, etcd-grove-03 7503647909; ledger "hNS H7 T3") **Code's
halves of a first start's data-directory claims, at the keep slot's own keys** (what a first start's crash-mode
`bootstrap` gives code, `bootOkK`'s crash-mode `HrDirs`): the claims on the data directory `jd`'s names and on the
member directory `jm`'s, `.except []`, and on the snapshot directory `js`'s but `db`, `.except [db]`, each at half: the
keys of the slot's `.first` data row after the backend's move (`dataKeepF … true`: `dataSubRow true`), which holds the
other halves. A directory's claims are disjoint (the shared mode's `NamesCoh`), so code's share of a name cannot be
keyed otherwise while the slot holds its half (until then code got `srvRestartDirsQ`/`snapDirOwnQ`/`snapFreeAllQ`,
keyed `.only [.touch]`, `.except snapDirNames` and each snapshot name: not satisfiable beside the slot). With the root
`dd`'s spine and call permission and the file system's invariants; the pure part names what H5's split needs: `member`
is `jm`, `snap` is `js`, each directory's names only its probe `.touch` (naming nothing, the probes done) and its
child (`snap`'s: `db`). H5, where the slot's row is joined into `srvSnapKeepK`, joins these halves with the slot's,
splits them at the whole claims, and gives code `srvRestartDirsQ`, `snapDirOwnQ` and `snapFreeAllQ` there. -/
def dataHalfK (dd : GoString) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (dq : DFrac) (qc : Qp) (jd jm js : Fs.Ino) (hd hm hs : Fs.NamesH),
    ⌜dd.length < 2 ^ 60 ∧
      hd.cur !! go!"member" = some (.dir jm) ∧ hd.cur !! go!".touch" = none ∧
      (∀ b, (hd.cur !! b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      hm.cur !! go!"snap" = some (.dir js) ∧ hm.cur !! go!".touch" = none ∧
      (∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) ∧
      hs.cur !! go!".touch" = none ∧ (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"])⌝ ∗
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R dd dq jd ∗ Fs.osCallPerm (Fs.callKey R dd) qc ∗
    Fs.osNames jd (.except []) (DFrac.own (1 : Qp).half) hd ∗
    Fs.osNames jm (.except []) (DFrac.own (1 : Qp).half) hm ∗
    Fs.osNames js (.except [go!"db"]) (DFrac.own (1 : Qp).half) hs)

end restartDirs

/-- **The rows' share of a name's claim** (etcd-grove-03 #50 7438061588: the constant `½`; code holds the other half).
(Moved here from `InvCrashImage.lean` by (G1) = (B1), 2026-12-06: `bootOkRK`'s crash-mode `Hpath` names it; hNS H3,
2026-12-07: moved down from `InvRestart.lean`, name and body unchanged, for `bootOkK`'s.) -/
def srvRowShare : Qp := (1 : Qp).half

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The member's configured peer URLs are its directory URLs** (2026-10-27, D22 J-T, W8; a
premise of `NewServer.spec`, of the caller's configuration): non-empty, each of only the scheme
`http` and a plain host (`http.urlRootPlain`), `http://` and the host one of the member's peer
URLs in the directory. The transport sends them in `X-PeerURLs` (`setPeerURLsHeader`), which a
peer's handler may add a remote for. -/
def peerURLsDir (dir : w64 → List GoString) (id : w64) (uvs : List _root_.Perennial.net.url.URL) :
    Prop :=
  uvs ≠ [] ∧ ∀ u ∈ uvs, http.urlRootPlain u ∧ go!"http://" ++ u.Host' ∈ dir id

/-- **A member's URL list within etcd's URL bounds** (fmt stage 1, 2026-11-24; #9's decision
7126397740, 2; a premise of `NewServer.spec`, of the caller's configuration, for its peer and its
client URLs): at most `etcdURLCountMax` URLs, each of only the scheme `http` and a plain host,
`http://host` at most `etcdURLLenMax` bytes (`plainURLsFit`). The server joins their strings
(`strings.Join`: `publishV3`'s log lines of the client URLs, kept in the server's attributes,
`srvAttrsRO`; the transport's `setPeerURLsHeader` of the peer URLs), which must stay below
`Join`'s length bound. -/
def etcdURLsFit (uvs : List _root_.Perennial.net.url.URL) : Prop :=
  uvs.length ≤ etcdURLCountMax ∧ plainURLsFit uvs

/-- The strings of URLs within etcd's URL bounds (`types.URLs.StringSlice`'s, `http://host` of each)
are at most `etcdURLCountMax`, of at most `etcdURLLenMax` bytes each (`srvAttrsRO`'s bound). -/
theorem etcdURLsFit.strings {us : List _root_.Perennial.net.url.URL} {ss : List GoString}
    (hf : etcdURLsFit us) (hl : ss.length = us.length)
    (hs : ∀ (j : Nat) (u : _root_.Perennial.net.url.URL), us[j]? = some u → http.urlRootPlain u →
      ss[j]? = some (go!"http://" ++ u.Host')) :
    ss.length ≤ etcdURLCountMax ∧ ∀ s ∈ ss, s.length ≤ etcdURLLenMax := by
  refine ⟨by rw [hl]; exact hf.1, fun s hs' => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
  have hju : j < us.length := hl ▸ hj
  have hu := hs j us[j] (List.getElem?_eq_getElem hju) (hf.2 _ (List.getElem_mem hju)).1
  rw [List.getElem?_eq_getElem hj] at hu
  rw [Option.some.inj hu]
  exact (hf.2 _ (List.getElem_mem hju)).2

/-- A one-member directory is well formed, of a member other than `0` with a plain URL. -/
theorem dirOne_ok (id : w64) (url : GoString) (hid : id ≠ W64 0) (hpl : types.plainPeerURL url) :
    netDirOk (dirOne id url) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dirOne; rw [if_neg (fun e => hid (by rw [← e]; rfl))]
  · intro i j h hi hj
    unfold dirOne at hi hj
    split at hi <;> split at hj <;> simp_all
  · intro i s hs
    unfold dirOne at hs
    split at hs
    · simp at hs; subst hs; exact hpl
    · simp at hs

/-- A one-member directory's only member. -/
theorem dirOne_member (id : w64) (url : GoString) (f : w64) (hf : dirOne id url f ≠ []) : f = id := by
  unfold dirOne at hf
  by_cases h : f = id
  · exact h
  · simp [h] at hf

omit [MemStorReg GF] in
/-- **A member's URLs, as the transport's `AddPeer` takes them** (rafthttp stage 6d): of a
well-formed directory's member `pid` (one of raft's peers, the directory's members), non-empty,
plain, of hosts the directory gives `pid`. -/
theorem addPeer_dir (γn : NetNames GF) (dir : w64 → List GoString) (hγ : γn.dir = dir)
    (hd : netDirOk dir) (ps : List w64) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps) (pid : w64)
    (hp : pid ∈ ps) (ss : List GoString) (hss : ss = dir pid) :
    ss ≠ [] ∧ (∀ s ∈ ss, types.plainPeerURL s) ∧
      (∀ h, go!"http://" ++ h ∈ ss → (netRh γn).owner h = pid) ∧ (netRh γn).member pid := by
  subst hss hγ
  refine ⟨(hps pid).2 hp, fun s hs => hd.2.2 pid s hs, fun h hm => ?_,
    (netRh_member γn pid).2 ((hps pid).2 hp)⟩
  rw [netRh_owner]
  exact netOwner_of_mem γn.dir hd.2.1 pid h hm

omit [MemStorReg GF] in
/-- **The transport's configured peer URLs are its member's** (D22 J-T, W8): from the directory. -/
theorem trURLsOk_of_dir (γn : NetNames GF) (dir : w64 → List GoString) (hγ : γn.dir = dir)
    (hd : netDirOk dir) (ps : List w64) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps) (id : w64)
    (hid : id ∈ ps) (uvs : List _root_.Perennial.net.url.URL) (hu : peerURLsDir dir id uvs)
    (hf : etcdURLsFit uvs) :
    trURLsOk (netRh γn) id uvs := by
  obtain ⟨-, hpl, hown, -⟩ := addPeer_dir γn dir hγ hd ps hps id hid (dir id) rfl
  exact ⟨hu.1, fun u hu' => ⟨(hu.2 u hu').1, hpl _ (hu.2 u hu').2, hown _ (hu.2 u hu').2,
    (hf.2 u hu').2⟩⟩

omit [MemStorReg GF] in
/-- The members' loop's coverage, a step further: the ids added so far (`L`, within `L'`), and
the next member's if it is another. -/
theorem membersCov_step (mps : List (Loc × w64)) (id : w64) (L L' : List w64) (n : Nat)
    (px : Loc × w64) (hpx : mps[n]? = some px)
    (hcov : ∀ (k : Nat) (p : Loc × w64), k < n → mps[k]? = some p → p.2 ≠ id → p.2 ∈ L)
    (hL : ∀ x ∈ L, x ∈ L') (hx : px.2 ≠ id → px.2 ∈ L') :
    ∀ (k : Nat) (p : Loc × w64), k < n + 1 → mps[k]? = some p → p.2 ≠ id → p.2 ∈ L' := by
  intro k p hk hp hne
  by_cases hkn : k < n
  · exact hL _ (hcov k p hkn hp hne)
  · have : k = n := by omega
    subst this
    rw [hpx] at hp
    cases hp
    exact hx hne

omit [MemStorReg GF] in
/-- The members' loop done: every other member of the network (a directory member, so one of
raft's peers, `Members()`'s) is among the ids added. -/
theorem membersCov_done (γn : NetNames GF) (dir : w64 → List GoString) (hγ : γn.dir = dir)
    (ps : List w64) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps) (mps : List (Loc × w64))
    (hmps : mps.map Prod.snd = ps) (id : w64) (L : List w64) (n : Nat) (hn : mps.length ≤ n)
    (hcov : ∀ (k : Nat) (p : Loc × w64), k < n → mps[k]? = some p → p.2 ≠ id → p.2 ∈ L) :
    ∀ f, (netRh γn).member f → f ≠ id → f ∈ L := by
  intro f hf hne
  have hfp : f ∈ ps := (hps f).1 (by rw [← hγ]; exact (netRh_member γn f).1 hf)
  rw [← hmps] at hfp
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hfp
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
  exact hcov k p (by omega) (by rw [List.getElem?_eq_getElem hk, hkp]) hne

/-- `n` copies of `P` and `n` of `Q` are `n` of `P ∗ Q`. -/
theorem replicate_sep (P Q : IProp GF) (n : Nat) :
    ([∗list] _x ∈ List.replicate n (), P) ∗ ([∗list] _x ∈ List.replicate n (), Q) ⊢
      [∗list] _x ∈ List.replicate n (), iprop(P ∗ Q) :=
  BigSepL.bigSepL_sep_eqv.2

/-- A cluster member (`*membership.Member`), read-only, its peer URLs (D21 M2, 2026-10-19) the
directory's for its id (`dir`: the URLs serve that member). (Unit N4, 2026-10-17, until 2026-12-11: also
that they parse, the opaque `membership.peerURLsOk`, false for a host without a port and used by no proof;
ledger "`membership.peerURLsOk` …".) -/
def memberRO (dir : w64 → List GoString) (m : Loc) : IProp GF :=
  iprop(⌜m ≠ null⌝ ∗ ∃ (v : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member)
      (us : List GoString), m ↦□ v ∗ v.RaftAttributes'.PeerURLs' ↦*□ us ∗
    ⌜us = dir v.ID'⌝)

instance memberRO_persistent (dir : w64 → List GoString) (m : Loc) :
    Persistent (memberRO (GF := GF) dir m) := by
  unfold memberRO; infer_instance

-- (D22 J1a, 2026-10-26) `memberDirIs` moved to `SnapRO.lean`.

-- (2026-11-01, J8a-5) the fresh alarm store's opaque token `alarmFresh` is gone: the store's user
-- holds half of its map (`alarmEmpty`, `api/v3alarm/Defs.lean`).

-- (D22 J1a) the stores' apply contracts (`alarmApplyOk`, `authApplyOkM`, `authApplyOk`,
-- `lessorApplyOk`, `clusterApplyOk`) moved to `SnapRO.lean`.

-- (2026-11-12, approved by the user via etcd-grove-81) The opaque `ckptEffectsOk`, the lessor's
-- checkpointer's effects (D14g), is deleted: no checkpointer is ever installed (`NewServer.spec`
-- takes the `LeaseCheckpoint` feature off, `lessorInv` records `cp = nil`), so the loop never
-- proposes and `Renew` never calls `cp`: it covered no call (`notes/decisions.md`, D14g superseded).

-- (#89, 2026-12-04) The opaque `authRecordsFit` (the auth store's records fit bbolt's value bound, a
-- premise of `auth.NewAuthStore`'s axiom and `NewServer.spec` since unit N4, 2026-10-17) is deleted: no
-- proof used it (a record above the bound makes the backend's put an `lg.Fatal` exit, which the proved
-- realization `real_batchTxLkR` covers; `nonissues/etcd-auth-record-too-large-fatal.md`).

/-- **The configurations `bootstrap`'s contracts cover, at either start** (2026-11-03, the
whole-`bootOk` review, C): a quota bbolt can map (`storage.openMmapOk`: `newBackend` panics
otherwise), a batch limit the backend's model admits (`openLimit cfg` positive and at most `2 ^ 57`:
`bootOk`'s `Hbe`, `d.P.Wf`; Go takes any `BackendBatchLimit`, `storage/backend.go:36-41`), no
bootstrap defragmentation (`BootstrapDefragThresholdMegabytes = 0`, `bootstrap.go:343-348`: `Defrag`
is not modeled, and `bootWB` counts no defrag session), and raft's timing (`1 < ElectionTicks`,
which `Hraft`'s `ConfigValid` needs). Until then the last came only from the examples' `cfgOk`.
(2026-11-03, the final whole-`bootOk` review's S2: until then also `TickMs ≠ 0`, for `Hraft`'s
`heartbeat ≠ 0`, false of Go at `TickMs = 2 ^ 58`, where the wrapping heartbeat is `0`; `Hraft` now
states the heartbeat Go computes, true at every `TickMs`, and `NewServer`, which starts the ticker,
takes its sign, `raftNode.bootCfg`.) The examples' configuration (`examples/lib/etcdstart/common.go`)
meets all. (Sweep repairs 1, R1-2, L4, 2026-11-07: until then also `cfg.Logger' ≠ null`, which a
zero `&zap.Logger{}` meets and on which `bootstrap` panics at its first log line; the logger is now
`zapLoggerOk cfg.Logger'` in the contracts' preconditions, an `IProp`.) (2026-11-25,
`notes/axiom-review/transport-emptycn.md`) And peer TLS without a certificate (`transport.tlsEmpty
cfg.PeerTLSInfo'`, Go's `PeerTLSInfo.Empty()`): `bootstrap`'s round tripper and `NewServer`'s
transport are `transport.NewTimeoutTransport(cfg.PeerTLSInfo, ...)`, whose trust-boundary spec covers
only that case (with `EmptyCN` and a certificate, Go's `ClientConfig` can panic:
`issues/etcd-transport-emptycn-cert-reread-panic.md`).
(Claim #34, the final stage,
2026-11-25, approved by coordinator-E on #34: the WAL's fsync on, `UnsafeNoFsync = false`: at `true`
`bootstrapNewWAL` calls `SetUnsafeNoFsync`, and the open WAL `bootOk`'s `Hwal` promises, whose `Sync`s
fsync, is not Go's; until then the contracts covered it, false of Go there; ledger 2026-11-25
"`bootCfgOk`: `UnsafeNoFsync` off".) (Lease timing S5 stage B, 2026-12-06, ledger "`bootCfgOk`: the
lessor's handover slack") And a `LeasePromoteExtension` whose window's half is positive
(`config.leaseExtOk`: `≤ 0`, the default, or `≥ 3`ns): `Start`'s `leasePrimaryLoop` ticks every `δ/2`
and `time.NewTicker` panics on a non-positive period (`nonissues/etcd-lease-primary-ticker-tiny-extension.md`);
since r40 (2026-12-09, coordinator-E #84 7559695191) also at most `config.leaseDMax` when set, the extension the
lessor's `Promote` covers. (r40's raft-clock bounds, `0 < TickMs ≤ 2^20`, `ElectionTicks ≤ 2^19`, were here
briefly on 2026-12-09; the lessor's minimum TTL is `lease.minTTLCfg`'s, beside `raftNode.bootCfg`.) -/
def bootCfgOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  storage.openMmapOk cfg ∧
    0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57 ∧
    cfg.BootstrapDefragThresholdMegabytes' = W64 0 ∧
    1 < sint.Z cfg.ElectionTicks' ∧
    transport.tlsEmpty cfg.PeerTLSInfo' ∧ cfg.UnsafeNoFsync' = false ∧
    config.leaseExtOk cfg.LeasePromoteExtension'

/-- **The bootstrapped record `b`** (see the file header) of the configuration `cfg` for this node `id` of the cluster with
raft's names `γ` and the bootstrap log `bootLog`, the backend's write-back budget `N + 7` (D14g,
2026-10-17: what the backend has, within its `2 ^ 62` bound, `backend.bgOk`: `N` for the applied
entries, `NewServer.spec`'s lifetime bound, and seven for the construction: `mvcc.New` two,
`NewLessor` one, `NewAuthStore` two, `NewAlarmStore` one, `SetTxPostLockInsideApplyHook` one;
until then `2 ^ 64 + 3`, which no backend has); the post-lock hook unset (nil).
(hNS H3, 2026-12-07; coordinator-E #84 7469560227 Q2: generalized in place, as `bootOkRK` for `bootOkR`, "one source")
At the backend open's mode tag `t`: plain (`none`, `bootOk`, `bootOk_eq`: today's text, `rfl`), or crash mode
(`some i0`, the first start's crash-mode contract `bootstrapContractK`), where six rows are lent, the keep slot holding
the rest: the WAL (`Hwal`, `wal.bootOkL` at the created WAL `h`, the parameter `hw` when given: the history handle
is in the slot's `walNoSaveF`, the area's crash token in `srvWalKeep`), the backend's post at the tag (`Hnew`,
`newPostKM … t`: the stop channels at the tag), code's share of the backend path's claim (`Hpath`, as `bootOkRK`'s),
and code's half of the snapshot and data directories' claims (`Hsdo`, `Hsfree`, `HrDirs`: the slot's data row
`dataKeepF` holds the other half). -/
def bootOkK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) (b : Loc) (t : Option Fs.Ino)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (hw : Option (WalH GF) := none)
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) (rd : Bool := false)
    (Prt : GoInterface → IProp GF := transport.peerRtOk) : IProp GF :=
  iprop(∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
      (bw : bootstrappedWAL) (bc : bootstrappedCluster) (bv : bootstrappedRaft) (cv : Config)
      (lok : GoInterfaceOk) (γs : MemStorNames) (pv : List Peer) (ps : List w64)
      (rms : List Loc) (cid : w64) (cil : Loc) (γA : ApplyNames)
      (d : mvcc.KBReal) (D : backend.Data),
    -- the records
    "Hb" ∷ b ↦ bs ∗ "Hsto" ∷ bs.storage' ↦ sto ∗ "Hbk" ∷ sto.backend' ↦ bk ∗
    "Hbw" ∷ sto.wal' ↦ bw ∗ "Hbc" ∷ bs.cluster' ↦ bc ∗ "Hbv" ∷ bs.raft' ↦ bv ∗
    -- (the keep-alive stage's K7, 2026-11-01, the user's decision) the peers' round tripper a
    -- `*http.Transport` (`bootstrap`'s `prt`, from `rafthttp.NewRoundTripper`, `bootstrap.go:72`:
    -- `transport.NewTimeoutTransport`'s), which `NewServer` stores in `peerRt` and `LeaseRenew`
    -- forwards a follower's renewal through (`srvPeerRt`)
    -- (T5(b) (i), 2026-12-05) and a round tripper of every network (`transport.peerRtOk`)
    -- (etcd-grove#94 pinH interp-reach, 2026-12-16) at the parameter `Prt`, `transport.peerRtOk` by default: the
    -- interim bootstrap axioms pass `transport.peerRtOkP Q` for every reading `Q` of the HTTP boundary's predicates
    "#Hprt" ∷ Prt bs.prt' ∗
    -- (2026-10-31, `notes/axiom-review/savesnap.md`) the WAL, which `NewStorage`'s contract takes
    -- (2026-11-03, the WAL's API, approved change 2; its slot, the slot convention) the new WAL
    -- opened in the configuration's WAL directory, and the purge's right (`wal.bootOk`)
    -- (hNS H3) at the tag `t`: crash mode, lent (`wal.bootOkL`; `wal.bootOkL_bundle` rebuilds `wal.bootOk`)
    "Hwal" ∷ (match t with
      | none => wal.bootOk cfg id cid bw.w'
      | some _ => ∃ h : WalH GF, ⌜hw = none ∨ hw = some h⌝ ∗ wal.bootOkL cfg id cid bw.w' h ∗
          (∃ qp, walAreaHeld h.toWalA qp)) ∗
    -- (D22 S-i, 2026-10-19) the snapshotter (`bootstrapSnapshot`'s `snap.New(lg, cfg.SnapDir())`,
    -- its fields set once), which the transport's snapshot handler and `applySnapshot` use
    -- (restart S6a, approved by the user 2026-11-13 via etcd-grove-81) in the data directory's
    -- snapshot directory (`cfg.SnapDir()`, a function of `DataDir`: `config.snapDirOf`), so that a
    -- restart's snapshotter writes the files of the first start's (wal-link, 2026-11-19, approved
    -- by the user via etcd-grove-03: the directory is the snapshotter's `dir` field, inside
    -- `isSnapshotter`; until then the opaque `snap.snapDBPath bs.ss'` and an equation `Hssp`, a pure
    -- function of the run's location, which made the premise of a cluster of several members
    -- unsatisfiable: `notes/snapdir-crossworld.md`)
    "#Hss" ∷ snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
    -- (restart S6a, M1, approved by the user 2026-11-13 via etcd-grove-81; the first start only,
    -- not `bootOkR`) the right to that snapshot directory (`snap.snapDirOwn`; claim #34, 2026-11-23,
    -- approved by the owner via the coordinator: the file extension's claim on every name of the
    -- directory but `db` and the canonical `.snap.db` names, which `bootstrapSnapshot` carves and the
    -- directory's invariant keeps, `snapDir_init`; until then an environment right over an opaque
    -- predicate)
    -- (hNS H3) at the tag `t`: crash mode, code's half (`snapDirOwnQ`); (hNS H7, T3, 2026-12-08) none: code's halves of
    -- the snapshot directory's claims are `HrDirs`'s `dataHalfK` (the slot's keys), split into this row at H5
    "Hsdo" ∷ (match t with
      | none => snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir'))
      | some _ => iprop(True)) ∗
    -- (S5, 2026-11-18) and the claims on that directory's snapshot names, every index's, free
    -- (`snapFreeAll`: the shared mode's claims on the names `bootstrap`'s new snapshot directory has,
    -- none of them a file), which the directory's invariant keeps for `SaveDBFrom`
    -- (hNS H3) at the tag `t`: crash mode, code's half (`snapFreeAllQ`); (hNS H7, T3) none: in `HrDirs`'s `dataHalfK`,
    -- split into this row at H5
    "Hsfree" ∷ (match t with
      | none => snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir'))
      | some _ => iprop(True)) ∗
    -- `b.raft`: `NodeStartSpec`'s premises
    -- (2026-11-03, S2: until then `heartbeat ≠ 0`, false at `TickMs = 2 ^ 58`) the heartbeat as Go
    -- computes it (`time.Duration(cfg.TickMs) * time.Millisecond`, `bootstrap.go:563`, wrapping)
    -- (2026-11-05: until then `rnStartCfg`'s conjuncts spelled out) the configuration and the
    -- peers (`rnStartCfg`), this node's id, the peers distinct, non-zero, this node among them,
    -- the cluster's voters, and the bootstrap log theirs
    -- (premise-fixes-6) the wrapper's logger the configuration's (`bootstrapRaft`'s
    -- `lg: cfg.Logger`, `bootstrap.go:546,557`), so a zap logger by the contracts' precondition
    -- (`newRaftNode` logs through it; until then only `rnStartCfg`'s `bv.lg' ≠ null`)
    "%Hraft" ∷ ⌜rnStartCfg bv cv lok pv ps ∧ bv.heartbeat' = cfg.TickMs' * W64 1000000 ∧
      bv.lg' = cfg.Logger' ∧
      cv.ID' = id ∧ ps.Nodup ∧ W64 0 ∉ ps ∧
      cv.ID' ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot⌝ ∗
    "Hc" ∷ bv.config' ↦ cv ∗ "#Hlok" ∷ isLogger lok ∗
    -- (#94 pin32 G1, 2026-12-17) the logger's type: `NewRaftLoggerZap`'s `*zapRaftLogger` (`bootstrap.go:590`
    -- `Logger: NewRaftLoggerZap(cfg.Logger.Named("raft"))`, `zap_raft.go:39-42` its only return), so the pin gate
    -- keys `isLogger`'s calls to that type's methods
    "%Hlty" ∷ ⌜lok.ty = go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.zapRaftLogger.ty⌝ ∗
    "#Hreg" ∷ memStorReg bv.storage' γs ∗
    -- (out_size C2, 2026-11-12; approved by the user via etcd-grove-81) the fresh storage is sized
    -- (`MemStorNames.sz`, a ghost choice: `Append` then takes only entry objects at contents with
    -- `entSizeOk`, and `Entries` returns them cut at `maxSize`), as the node API's `isStorage` asks
    -- of a cluster that bounds proposed data (the server's: `maxData = some 2^30`). True of Go: a
    -- new member's storage is `bootstrapWAL`'s `MemoryStorage()` -- `raft.NewMemoryStorage()`,
    -- `SetHardState`, and `Append` of the fresh WAL's entries, of which there are none
    -- (`bootstrap.go`, `bootstrappedWAL.MemoryStorage`) -- so it holds only the dummy entry `{}`,
    -- without data, which `Entries` never returns; every later entry is one the server's raft loop
    -- appends from a `Ready` (`isRNMemStor`, `entsROz true`)
    "%Hγsz" ∷ ⌜γs.sz = true⌝ ∗
    -- (D19r (B), 2026-10-18) the registry's authority, given empty, back with the new storage
    "Hrauth" ∷ memStorRegAuth (GMap.insert bv.storage' γs.tuple (∅ : GMap Loc MemStorNamesRec)) ∗
    -- (2026-10-30, the repair: raft's two-writer `MemoryStorage` specs) the fresh storage as
    -- `NewMemoryStorage` leaves it: its lock, dummy entry and end, the "no snapshot taken yet"
    -- token (which `run`'s `Snapshot()` reads), its hard state and fresh state (which
    -- `StartNode`'s `bootStorage` takes, `srvMem_bootStorage`). Until then the storage's
    -- `isStorage`/`ownStorage`, the trusted `InitialState` closure, the snapshot token, the
    -- certificate registry's authority and the cap `1`.
    "#Hmlock" ∷ memStorLock bv.storage' γs ∗
    "#Hlog0" ∷ memLog γs 0 DFrac.discard [(zero_val EntryM : EntryM)] ∗ "Hend" ∷ memEnd γs 1 ∗
    "Hsnone" ∷ memSnapNone γs memSnapEmpty ∗
    "Hmeta" ∷ memStorMeta bv.storage' γs (HardStateM.mk (W64 0) (W64 0) (W64 0)) ∗
    "Hfresh" ∷ memStorFresh bv.storage' γs 0 memSnapEmpty ∗
    "Hpeers" ∷ bv.peers' ↦* pv ∗ "#Hctx" ∷ peersCtx pv ctxs ∗
    -- the cluster
    -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1, I1-I2: the approved interim claim) `Hrc`'s lock
    -- invariant now holds the cluster's version slot (`rcVerSlot`: `c.version` nil, or read-only and
    -- known); at boot `NewCluster` leaves it nil (`rcLockInv_boot`)
    "#Hcl" ∷ rnClusterOk bc.cl' ∗ "#Hrc" ∷ membership.isRaftCluster bc.cl' ∗
    -- (lease 7(b), 2026-12-09, coordinator-E #84 7554080062: an exception to #92's pause) the members' peer
    -- URLs the directory's (`srvClusterDir`): the request path's plain leader URLs
    "#Hrcd" ∷ srvClusterDir bc.cl' dir ∗
    "#Hcid" ∷ membership.clusterCid bc.cl' cid ∗ "%Hid" ∷ ⌜bc.nodeID' = id⌝ ∗
    -- (D43 M5e, 2026-10-26, the user's decision) its logger, read-only, a zap logger (sweep
    -- repairs 1, L4: until then only not nil) (`NewClusterFromURLsMap` sets `lg` from the
    -- configuration's logger): what `AddMember` and `RemoveMember` log through, `applyConfChange`'s
    "#Hclg" ∷ (∃ lgc : Loc, membership.rcLgAddr bc.cl' ↦□ lgc ∗ zapLoggerOk lgc) ∗
    -- (audit B4a, 2026-10-18) its `versionChanged` field, owned (the cluster not yet shared):
    -- `NewServer`'s `SetVersionChangedNotifier` writes it without the lock, and the cluster's
    -- apply contract `Hisc` (whose `SetVersion` reads it) is for after, the field read-only
    "Hvcn" ∷ (∃ v : Loc, membership.rcVersionChangedAddr bc.cl' ↦ v) ∗
    "#Hrms" ∷ bc.remotes' ↦*□ rms ∗ "#Hrmsi" ∷ ([∗list] m ∈ rms, memberRO dir m) ∗
    -- (the partition plan's S1, 2026-10-20) no remotes: the contract describes a new cluster's
    -- bootstrap (`Hnosnap`: raft started by `StartNode` with the members as peers, which
    -- `bootstrapRaft` does only for `!haveWAL && cfg.NewCluster`, where `bootstrapCluster` is
    -- `bootstrapNewClusterNoWAL`, whose `remotes` is nil; `remotes` is set only for a member
    -- joining an existing cluster). So `NewServer` calls `AddRemote` never, and the member's
    -- transport has no remote (`transportRemotes t []`, `srvNetMember`), which `CutPeer` needs.
    "%Hrms0" ∷ ⌜rms = []⌝ ∗
    -- (2026-11-03, the final whole-`bootOk` review's M2: until then `Hdirps`, the directory's
    -- members raft's peers, at most `2 ^ 20`, a fact of the caller's `dir` and `γ.vs`, now
    -- `NewServer`'s premise, the transport's slot `rafthttp.bootCfg dir γ.vs`)
    -- (D21 M2, 2026-10-19) the members' records name each member's own URLs (`dir`, D21b's
    -- deployment fact): `Members()` returns members whose peer URLs are the directory's;
    -- (2026-10-24, rafthttp stage 6d) raft's peers, in order (both sorted by id: `Members()`'s
    -- `MembersByID`, `bootstrapRaftFromCluster`'s peers from `MemberIDs()`)
    -- (2026-12-11, `notes/specs-only/ledger.md`, "`bootClusterRows.spec` …": until then the persistent
    -- `Members()` contract, false once the members change) the members `bootstrap` made (`Hmem`'s) the
    -- directory's, `ps` in order (`membersDirOk`; `Members()` of them: `members_wp_dir`)
    "#Hmembers" ∷ ⌜membersDirOk (memBoot γ.boot) ps dir⌝ ∗
    -- the cluster's apply contract (unit N4, 2026-10-17) at the backend's batch lock and any frozen
    -- hook (its writes: one write-back each, `membershipBackend`'s `LockInsideApply`/`Unlock`, as the
    -- stores', D14f); (D22, 2026-10-23: the backend over every bucket) its writes' effect on the
    -- tracked buckets and its in-memory members (`srvRestOwn`), `SetDowngradeInfo` with the write
    -- right (`srvRestRW`); (D22 receiver epochs, S7e, 2026-10-23) on whichever backend its `be` field
    -- names, which `bootstrap` set to the boot backend and gives owned (`clusterBeOn`: no lock guards
    -- it, the apply thread is its only user); until then for the boot backend's batch lock only.
    -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1, `notes/bootstrap-proof-plan.md` §7.1 I3) Only
    -- its rows not yet proved (`clusterApplyRest`: `SetVersion`, `UpdateAttributes`,
    -- `SetDowngradeInfo`, the cluster not nil); its `Version`/`ID` rows, the lessor's contract
    -- (`lease.clusterOk`, until then `Hclok`) and the monotone `Version()` (`clusterVersionMono`,
    -- until then `Hcvm`) are proved of `Hrc` (the lock's version slot) and `Hcid`: `ClusterLaws.lean`
    -- (cluster-writers, 2026-12-08, coordinator-E #84 7525570448) the rows themselves no longer here:
    -- proved (`clusterApplyRest_of`, `ClusterLaws.lean`, of the writers' specs); only the cluster not nil
    "%Hclnn" ∷ ⌜bc.cl' ≠ null⌝ ∗
    "HclBe" ∷ clusterBeOnU bc.cl' d.be (membership.memUrls (memBoot γ.boot)) ∗
    -- (D22, 2026-10-23; option (i) of "D22c decided") the cluster's in-memory members, as
    -- `bootstrap` made them: the boot log's (`memBoot`, the members whose JSON the bootstrap
    -- entries' contexts are, each with its entry's node as its id: `ccMemberAt`, 2026-11-02, the
    -- backend-auth-split stage)
    -- (2026-12-22) with the apply thread's half of the version field
    "Hmem" ∷ (membership.clusterMem bc.cl' (memBoot γ.boot) ∗ membership.clusterVerTie bc.cl' restBootBk) ∗
    -- the consistent index and the apply protocol
    -- (2026-11-01, the user's decision, "bootOk's boot metadata": until then also `γA.m0 = (0, 0)`,
    -- a literal; now the data's facts `Hm0` and `HmEmpty`)
    "%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    -- (keepfix (c), step 1) the certificate-free triple predicate (step 2: `srvCITriple`); (bootstrap restart
    -- S4-A, 2026-12-02) the pair predicate `srvCIP` (a boot index at raft term 0), the boot ended
    "#HisCI" ∷ isCI cil γA.ci (srvCIP γ.cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA Rw Lk) ∗
    -- (D43 M5e, 2026-10-26, the user's decision) the backend's hooks, as `NewBackendHooks(cfg.Logger,
    -- ci)` makes them (`bootstrapBackend`, `bootstrap.go:258`): the server's `s.beHooks`, whose
    -- `SetConfState` `applyConfChange` calls, and (D22 J1a, 2026-10-26) which the snapshot path's
    -- `OpenSnapshotBackend` installs on each new backend (2026-11-03, the whole-`bootOk` review,
    -- I: stated once; until then a second copy for J1a)
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    -- (2026-11-01: `consInv_alloc`'s state, processed through the stored index `γA.m0.1`; until
    -- then `⟨0, 0, 0, false⟩`, a hidden copy of the literal)
    -- (keepfix-d, Hthr correction, 2026-11-27) the consistent index as Go leaves it: `bootstrapBackend` loads
    -- it (`bootstrap.go:316/324`, `recoverSnapshot` `:537/:542` at the pin 251a430ce), so its value is the
    -- stored index `γA.m0.1` (until then `0`, which a restart's loaded field contradicts)
    "Hthr" ∷ applyThread γA ⟨γA.m0.1, γA.m0.1, W64 0, false⟩ ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    -- (keepfix (c), 2026-11-28, R3/7e, approved) the apply thread's mirror of the raft term field: 0 on a
    -- first start (`NewConsistentIndex` zero-values it; no `SetRaftTerm` before `run`)
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    -- the boot backend's meta reads: `#HmetaSnap`'s output at the boot open (`boot_create`,
    -- `SnapApplyOpen.lean`: from the fresh keys and payment rights inside `OpenBackend`'s `openPre`,
    -- with `Hm0`), which `bootstrap`, names-only, does not let `NewServer` derive
    -- (2026-11-29, the meta-read fix: a wand the caller pays with one of the backend's reader slots,
    -- `metaSlot` (`mvcc.bkRTx`), which `applyMeta` owns: its `RLock` takes it, its `RUnlock` gives it
    -- back, its unlocked reads hold it with the batch lock's token, and a `Close` takes its open share
    -- back; until then `#Hmeta`, `isMetaBackend bk.be' (⊤ \ ↑applyN) (readView γA)`, persistent,
    -- whose token-free `RLock`/`RUnlock`/reads the real `readTx` does not meet)
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    -- (2026-11-29, the meta-read fix) the protocol's physical names carry the boot backend's open
    -- token's names (`bootstrap` makes `γA` as `γ0.withPh (futPhys π0 γB)`, `bootstrapBackend.lean`,
    -- and `futPhys` sets them from `γB`): what a `Close` of the backend needs to take the meta
    -- reader's open share back (`applyMeta_share`)
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      -- (I-R; D67 lead 10) the names' meta-read mode, `consInv_alloc`'s
      γA.rd = rd⌝ ∗
    -- (J8a-4, 2026-11-01, the user's decision: `notes/decisions.md`, "J8a-4") the meta reads of a
    -- backend the apply thread opens (`applySnapshot`'s `OpenSnapshotBackend`) at the protocol's
    -- names `π`, over an image whose meta keys are `π.m0`, at its fresh keys and payment rights
    -- (they come back): what `applySnapshot.specSnapM` takes
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        -- (keepfix (c), R1f) and the raft-term key the one it was opened with
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          -- (keepfix (c), R1e) the server's meta-keys resource with the raft-term key
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR γ.cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    -- the backend of the real instance, with the server's hooks (2026-11-01, J8a-1, approved: and
    -- its parameters `newBackend` configures, well-formed with the batch limit `openLimit cfg`, as
    -- `OpenSnapshotBackend`'s `openPre` requires of a snapshot's backend)
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      -- (the lease-revoke plan, 2026-10-31) the `Lease` bucket in the table, tracked, no hook
      -- keys: what a revocation's deletions from it take (`mvcc.storeRb`)
      mvcc.leaseParams d.P ∧
      -- (2026-11-02, the backend-auth-split stage, item E of the approved restatements) the alarm
      -- and auth buckets in the table (schema's `Alarm`, `Auth`, `AuthUsers`, `AuthRoles`, of
      -- `MustCreateBackendBuckets`' `AllBuckets`): what `NewAlarmStore` and `NewAuthStore` take of
      -- the buckets they create, so that they are among the backend's ghost names
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      -- (2026-11-22, the user's approval, branch `prove-ps2-members`) the membership's buckets in the
      -- table (schema's `Members`, `MembersRemoved`, `Cluster`, which `bootstrap`'s `cl.SetBackend`
      -- creates, `MustCreateBackendBuckets`, and `%HDr` says present): what `RaftCluster.SetBackend`
      -- and `MustDeleteMemberFromBackend` take of them since they were proved, so that they are among
      -- the backend's ghost names
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    -- (2026-11-02, the user's approval, branch `snap-window`) the backend's hooks are the server's
    -- `s.beHooks` (`bootstrapBackend`'s `OpenBackend(cfg, beHooks)`: `bcfg.Hooks = hooks`, which
    -- `New` stores in `b.hooks`): what the merged snapshot's window needs of its commit
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗

    -- (the integration with `construct`, 2026-10-17) what `backend.New` gives (item 6's
    -- `newPostK`, at the server's batch-lock resources: its hooks the server's, so its
    -- `isBackend` names the apply protocol's batch lock), as `bootstrap` leaves it: `D` the data
    -- at its return (the opened file and the empty buckets its sessions created), with an empty
    -- key bucket (a new cluster's); (2026-11-03, the whole-`bootOk` review, A) `N + 7` write-back
    -- tokens (`N` for the entries, seven for the construction) and the open token (`bootLeft`),
    -- not every token (`bFresh`: false after `bootstrap`'s own two write-backs; the bound is the
    -- contract's premise, `N + 7 + bootWB ≤ wbInit`, until then the post's `%HN`); and what
    -- `bootstrap` adds: the store's registration right (`bootBackend_of_bootLeft`
    -- turns `newPostK` into the resources `NewServer` uses)
    -- (hNS H3) at the tag `t` (`newPostKM`; `newPostK` is the tag `none`'s, `backend.newPostK_eq`)
    "Hnew" ∷ (match t with
      | none => backend.newPostK d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D
      | some _ => backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D t) ∗
    -- (claim tie step 4, ledger 2026-12-08) the apply thread's half of the backend's claim ghost, at no claim (a new
    -- cluster's backend: an empty `Meta` bucket; the batch lock's half is `metaTMR`'s row)
    "Hck" ∷ dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
    -- (2026-11-01, the user's decision, "bootOk's boot metadata") the boot data's meta keys are the
    -- protocol's initial ones: the consistent index and term stored in `D`'s `Meta` bucket are
    -- `γA.m0` (what `HmetaB`'s reads return and `batchLockInv γA`'s mirror starts at; a restart's
    -- `D` holds the last commit's)
    "%Hm0" ∷ ⌜metaIs D γA.m0 ∧
      -- (keepfix (c), R1f) the raft-term key the protocol's opened one
      metaRaftTermOf D = γA.rk0⌝ ∗
    "%HD" ∷ ⌜mvcc.keyView (backend.vData d.P (D, ⟨∅, W64 0⟩)) ∅⌝ ∗
    -- (premise fixes 5, 2026-11-10) no `#Hsz`: the Key bucket's size bound `mvcc.keySized` is proved
    -- (`mvcc.keySized_at`, from bbolt's `rtxSnap_size`); until then assumed here (D22 J1a)
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    -- (D22, 2026-10-23: the backend over every bucket; a widening of the fresh data directory's
    -- facts, until then the opaque tokens `bkFresh d.γB "lease"`, `"auth"`, `"alarm"`) every rest
    -- bucket of the fresh file empty (absent or empty), the membership's three present
    -- (`bootstrap`'s `cluster.SetBackend` creates them: `MustCreateBackendBuckets`)
    "%HDr" ∷ ⌜(∀ n ∈ mvcc.restBuckets, (D.lookup n).getD ∅ = ∅) ∧
      D.lookup go!"members" = some ∅ ∧ D.lookup go!"members_removed" = some ∅ ∧
      D.lookup go!"cluster" = some ∅⌝ ∗
    -- the fresh data directory's file (the environment assumption of `HD`/`HDr`) holds nothing in
    -- `Meta` (absent, or empty as `bootstrapBackend`'s `CreateMetaBucket` leaves it; a new
    -- cluster's bootstrap stores no meta key: `UnsafeSave` never stores index 0, nothing calls
    -- `SetConfState`): no consistent index stored, so `γA.m0 = (0, 0)` (`m0_of_metaEmpty`), and no
    -- compaction recorded (`noCmpData_of_metaEmpty`, `mvcc.store.restore`'s). (2026-11-01, the
    -- user's decision, "bootOk's boot metadata": until then `"%HnoCmp" ∷ ⌜mvcc.noCmpData D⌝`; until
    -- 2026-10-29 the token `mvcc.bkNoCmp d.γB` beside `Hnew`; until D22 S-g, D19l (v) (A), the
    -- opaque premise `mvcc.backendNoCompaction` of `NewServer.spec`)
    "%HmEmpty" ∷ ⌜(D.lookup go_etcd_io.etcd.server.v3.storage.schema.metaName).getD ∅ = ∅⌝ ∗
    -- (D22 S-j2, 2026-10-20; an environment assumption the user approved, "D22's environment
    -- assumptions approved") the backend file's directory entry is the server's: nothing else
    -- creates, renames or deletes a file at `<DataDir>/member/snap/db`. `applySnapshot`'s
    -- `storage.OpenSnapshotBackend` renames a received image onto it (`os.Rename`'s axiom takes it).
    -- (S5, 2026-11-18) The claim on that name, which names the backend's file (`backend.bPath`, what
    -- `backend.New` gives with the backend; until then the opaque `pathOwn`)
    -- (hNS H3) at the tag `t`: crash mode, code's share in some directory `J`, as `bootOkRK`'s (the keep slot's
    -- `KeepB` holds the name `db`, `srvDbName`; Q4, the claim's split, as B4-R settles it)
    "Hpath" ∷ (match t with
      | none => backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')
      | some _ => ∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) ∗
    -- (2026-11-04, the restart plan's R2b-3d, the user's approval) the backend's file is the
    -- configuration's backend path (`bootstrapBackend`'s `OpenBackend(cfg, ...)`, whose post gives it)
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir') ∗
    -- (AR-10 graceful rows, 2026-12-03; coordinator-E #50 7394149881) the data and member directories as a
    -- restart's `TouchDirAll`s take them (`srvRestartDirs`), for the graceful image (first start: `bootFs.touchMember.law` and `bootstrapSnapshot` give them)
    -- (hNS H3) at the tag `t`: crash mode, code's half (`srvRestartDirsQ`); (hNS H7, T3, 2026-12-08, coordinator-E #84
    -- 7503642509) code's halves of the data, member and snapshot directories' claims at the keep slot's keys
    -- (`dataHalfK`), which H5 joins with the slot's and splits into `srvRestartDirsQ`, `snapDirOwnQ`, `snapFreeAllQ`
    "HrDirs" ∷ (match t with
      | none => srvRestartDirs cfg.DataDir'
      | some _ => dataHalfK cfg.DataDir'))
    -- (R-D1, 2026-11-04) no row for the error paths' close: `bootstrappedServer.Close` is
    -- translated and proved (`bootstrappedServer.Close.spec`, one-shot: it takes the backend's whole
    -- open token), and `NewServer`'s proof reassembles what it takes; until then the opaque
    -- `"#Hclose" ∷ □ {{ True }} b.Close() {{ True }}`, false (a second call panics)

/-- **The bootstrapped record `b`** (`bootOkK`'s docstring) **at the plain open's tag**: `bootOkK … none`, the text it
had before hNS H3 (`bootOk_eq`, `rfl`; coordinator-E #84 7469560227 Q2). -/
def bootOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) (b : Loc)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (rd : Bool := false)
    (Prt : GoInterface → IProp GF := transport.peerRtOk) : IProp GF :=
  bootOkK cfg γ id ctxs N dir b none Rw Lk Ir (rd := rd) (Prt := Prt)

theorem bootOk_eq (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) (b : Loc) (Rw : TRow GF) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (rd : Bool := false) :
    bootOk (GF := GF) cfg γ id ctxs N dir b Rw Lk Ir rd = bootOkK cfg γ id ctxs N dir b none Rw Lk Ir (rd := rd) := rfl

/-- **The configuration's URLs, as `bootstrap` reads them** (D19r (F), 2026-10-18): the peer and
client URL slices and the initial cluster's map (member name to its peer URLs' slice), with their
contents. -/
structure BootURLs [GooseExts] where
  peer : List _root_.Perennial.net.url.URL
  client : List _root_.Perennial.net.url.URL
  initMap : GMap GoString GoSlice
  initURLs : GoString → List _root_.Perennial.net.url.URL

/-- **And at a first start** (2026-11-03, the whole-`bootOk` review, C): a new cluster
(`NewCluster`: the peers and the empty remotes are `bootstrapNewClusterNoWAL`'s,
`bootstrap.go:519-528`), no discovery service (`ShouldDiscover` is
`len(DiscoveryCfg.Endpoints) > 0`, `config.go:311-313`: the members would be the service's,
`bootstrap.go:387-405`; a restart only warns, `:415-420`), and (Q8, 2026-11-02, moved here from the
examples' `bootPremise`) the initial cluster's member names valid UTF-8 (`bootstrap` keeps a name
raw in the cluster's members while the peers' contexts, `json.Marshal` of them, decode with U+FFFD
in its place, so `bootOk`'s members are the contexts' decodings only for valid names), and (wal-fsfix,
2026-11-20, the user's decision) the data directory fits (`Fs.DirFits`: under 3800 bytes, no component
over 255; the examples' `memberDataDir name` with a name of at most 200 bytes,
`dirFits_memberDataDir`), so every path `bootstrap` and the server make below it fits (`PathFits`),
which the no-error premise needs (`NoIoErr` covers only paths that fit, the user's A1 decision): a
longer one fails on Linux with `ENAMETOOLONG`. (wal-fsfix2, 2026-11-20) In particular the `PathFits`
conjuncts of `bootOk`'s claims on the backend's file (`Hpath`) and the snapshot files (`Hsfree`)
follow from it (`config.pathFits_backendPathOf`, `config.pathFits_snapDir_child`: `config.snapDirOf`
is Go's `filepath.Join(d, "member", "snap")`), not asserted beyond this precondition. -/
def bootCfgFresh (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) : Prop :=
  cfg.NewCluster' = true ∧ cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0 ∧
    (∀ k, (U.initMap.lookup k).isSome → utf8Valid k) ∧ Fs.DirFits cfg.DataDir'

/-- **A first start of a new cluster, the members given or discovered**: `bootCfgFresh` without its clause on the
discovery endpoints. With endpoints, `U` is the configuration's own initial cluster (the member's entry alone), and the
cluster `bootstrap` makes is another one, the discovery service's (`bootSrc`, `BootSrc.lean`). -/
def bootCfgNew (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) : Prop :=
  cfg.NewCluster' = true ∧ (∀ k, (U.initMap.lookup k).isSome → utf8Valid k) ∧ Fs.DirFits cfg.DataDir'

/-- **What the server's construction takes of the start condition `Fr`** its `bootstrap` contract is stated at: the data
directory fits. `Fr` is `bootCfgFresh` (no discovery) or `bootCfgNew`. -/
class BootStart (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop) : Prop where
  fits : ∀ cfg U, Fr cfg U → Fs.DirFits cfg.DataDir'

instance : BootStart bootCfgFresh := ⟨fun _ _ h => h.2.2.2⟩

instance : BootStart bootCfgNew := ⟨fun _ _ h => h.2.2⟩

theorem bootCfgFresh.new {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {U : BootURLs} (h : bootCfgFresh cfg U) : bootCfgNew cfg U :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- **The configuration's URLs, read-only** (persistent; D19r (F)): what `bootstrap` reads of the
configuration beyond its scalar fields (`VerifyBootstrap`, `NewClusterFromURLsMap`, the member's
id from its peer URLs and the cluster token). (pending-callees, 2026-12-11, ledger "advertiseMatchesCluster: the
in-place sort"; m1-adv, 2026-12-11, ledger "advertiseMatchesCluster: unprovable over the real code"; I-B) The member
advertises exactly its entry of the initial cluster, one plain `http://host:port` URL (`config.advOk`):
`VerifyBootstrap`'s `advertiseMatchesCluster` sorts that entry in place (`config.go:263`, storing nothing on one
element, so the slices stay read-only) and compares it with the advertised URLs by `netutil.URLStringsEqual`, which
resolves hosts by DNS unless the lists are equal. The deployments check it in Go (`examples/etcd/dist/server`'s
`inCluster`, the names distinct by `WellFormed`). It replaces "every entry sorted" (`config.urlsSorted`): the other entries are
never sorted in place (`member.go:65` and `cluster.go`'s sorts are on copies). -/
def bootCfgRO (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) : IProp GF :=
  iprop(cfg.PeerURLs' ↦*□ U.peer ∗ cfg.ClientURLs' ↦*□ U.client ∗
    cfg.InitialPeerURLsMap' ↦$□ U.initMap ∗ ([∗map] k ↦ sl ∈ U.initMap, sl ↦*□ U.initURLs k) ∗
    ⌜(U.initMap.lookup cfg.Name').isSome → config.advOk U.peer (U.initURLs cfg.Name')⌝)

instance bootCfgRO_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) : Persistent (bootCfgRO (GF := GF) cfg U) := by
  unfold bootCfgRO; infer_instance

/-- **`bootstrap`'s contract** (D13b: a premise of `NewServer.spec`, see the file header): on the
configuration `cfg` with its URLs `U` read-only (D19r (F): the member id `id` and the bootstrap
log are what Go computes from them) and the storage registry's authority, empty (D19r (B): the
new `MemoryStorage` joins it; until then the contract gave its registration with no authority,
which no update can), an error, or the record with `bootOk` (at the write-back budget
`N + 7`). (2026-11-03, the whole-`bootOk` review, A and C) For the configurations it covers
(`bootCfgOk`, `bootCfgFresh`: until then every configuration, including ones where Go panics or
does otherwise) and a budget `bootstrap`'s own write-backs leave (`N + 7 + bootWB ≤ wbInit`).
(2026-11-03, the final whole-`bootOk` review's M1) On a disk that cooperates with `bootstrap`'s own
I/O, where it would otherwise panic: bbolt opens the backend file (`storage.dbOpensOk`,
`newBackend`'s `lg.Panic` on `OpenBackend`'s goroutine) (wal-link L3, 2026-11-19: until then also the WAL
created, `storage.walCreateOk`, `bootstrapNewWAL`'s `lg.Panic`, which the run's no-I/O-error semantics over
the real WAL now gives); its other I/O failures return an error or
call `lg.Fatal`, which does not return (`zap.Logger.Fatal.spec`). (Sweep repairs 1, R1-2, L4,
2026-11-07) With a zap logger (`zapLoggerOk cfg.Logger'`): `bootstrap` logs through it from its first
line (`bootstrap.go:64`, `:92`), and on a zero `&zap.Logger{}` panics; until then the contract
covered any non-nil logger (`bootCfgOk`'s `cfg.Logger' ≠ null`), so it was false of Go there and
every closed theorem assuming it held vacuously on that account. (Premise fixes 1, 2026-11-10) With
the feature gate `nil` or a feature gate (`isFeatureGate`, which answers `NonBlockingDefrag`, as
`storage.openPre`): `newBackend` (`storage/backend.go:50-51`) asks a non-`nil` gate for it, and
`featuregate` panics on an unregistered feature; until then the contract covered every gate, so it
was false of Go there (the premise attack; `examples/premisefix/bootfg`, `featuregate.New`'s empty
gate panics in `bootstrap`). The other configuration fields `bootstrap` reads and no precondition
fixes (`MaxLearners`, `BackendBatchInterval`, `BackendFreelistType`,
`MaxRequestBytes`, `PreVote`, `BootstrapTimeout`) make it return an error or do what `bootOk` says
(2026-11-25: until then `PeerTLSInfo` was listed here too, but with `EmptyCN` and a certificate its
`ClientConfig` can panic, `issues/etcd-transport-emptycn-cert-reread-panic.md`; it is `bootCfgOk`'s
`transport.tlsEmpty` now), and `MemoryMlock`'s failure is `storage.dbOpensOk`'s. (wal-link P2, 2026-11-19)
The WAL's slot `wal.bootRes` (since 2026-11-24 without the token `dataDirFresh`, which `dataAreaFresh`
subsumes): the configuration's dedicated WAL directory
the member's (`srvWalDirOf`, under its own `fsExt` root) and that WAL area fresh (`walAreaFresh`:
what `wal.Create` takes of it), over layer 1's resources; until then the data directory alone, no
dedicated WAL directory. (d6 §13.12.3 step (i), 2026-12-06; ledger) At every link `Lk` and row `Ir` the caller
gives (`Lk.B`, `∀ γB, Ir γB`), as the `bootstrap.spec*` axioms: until then at `bootOk`'s defaults (`TLink.triv`,
`fun _ => True`), so the server could not hand `bootstrap` its own link. (#102 item 11, 2026-12-22) The package's
`isPkgInit` is in the precondition, as in the `bootstrap.spec*`: `bootOk` holds the `isPkgInit` of packages it imports
(the WAL's), so until then the contract gave facts it had not asked for. (discovery, 2026-12-28) At the
start condition `Fr`: `bootCfgNew` for a caller with a discovery service, which lends `bootSrc` as the frame of
`bootstrapContractF`. -/
def bootstrapContract (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) :
    IProp GF :=
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool),
      ({{ -- (#102 item 11, 2026-12-22) the package's initialization, whose facts `bootOk` gives back in part
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜bootCfgOk cfg ∧ Fr cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧
          storage.dbOpensOk⌝ ∗
        -- (sweep repairs 1, L4) a zap logger
        zapLoggerOk cfg.Logger' ∗
        -- (premise fixes 1) the feature gate `nil` or one that answers `NonBlockingDefrag`
        -- (`storage.openPre`'s)
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        -- (sweep repairs 1, B4) `ETCD_VERIFY` off: its backend's lock checks return (`bootOk`'s
        -- `isBackend` carries it)
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        wal.bootRes cfg ∗
        -- (keepfix (c), 2026-11-28) a committed entry of the cluster has a non-zero term (`bootstrap.spec`'s)
        srvTermPos γ.cl ∗
        -- (d6 §13.12.3 step (i), 2026-12-06) the caller's link (its boot part) and row, as `bootstrap.spec`
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          bootOk cfg γ id ctxs N dir b (Lk := Lk) (rd := rd) (Ir := Ir) }}))

instance bootstrapContract_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString) {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} :
    Persistent (bootstrapContract (GF := GF) cfg U γ id ctxs N dir Fr) := by
  unfold bootstrapContract; infer_instance

/-- **`bootstrapContract` with a frame `R`** (2026-11-27, restartN's first boots): the caller lends `R` to
`bootstrap` for the call and gets it back, on an error too. `bootstrapContract` is the case `R = emp`
(`bootstrapContractF_of`). For a caller that keeps a resource across the call (restartN's first boots: the
other members' peer addresses, not yet served). -/
def bootstrapContractF (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : IProp GF :=
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool),
      ({{ R ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜bootCfgOk cfg ∧ Fr cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧
          storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        wal.bootRes cfg ∗
        -- (keepfix (c), 2026-11-28) `bootstrapContract`'s premise (the merge of lean's frame form)
        srvTermPos γ.cl ∗
        -- (d6 §13.12.3 step (i), 2026-12-06) `bootstrapContract`'s link and row
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        R ∗ (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          bootOk cfg γ id ctxs N dir b (Lk := Lk) (rd := rd) (Ir := Ir)) }}))

instance bootstrapContractF_persistent (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString) {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} :
    Persistent (bootstrapContractF (GF := GF) R cfg U γ id ctxs N dir Fr) := by
  unfold bootstrapContractF; infer_instance

/-- **`bootstrapContract` is `bootstrapContractF` at any frame**: the contract with no resource of its own
is used framing `R` around the call. -/
theorem bootstrapContractF_of (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString) {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} :
    bootstrapContract (GF := GF) cfg U γ id ctxs N dir Fr ⊢
      bootstrapContractF (GF := GF) R cfg U γ id ctxs N dir Fr := by
  iintro #H
  iunfold bootstrapContract at H
  iunfold bootstrapContractF
  imodintro
  iintro %Lk %Ir %rd %Φ !> ⟨HR, Hpre⟩ HΦ
  iapply H $$ %Lk %Ir %rd Hpre
  iintro !> %b %err Hpost
  iapply HΦ
  iframe

/-- **The boot apply thread on a fresh file** (2026-11-01, "bootOk's boot metadata"): `bootOk`'s
`Hthr`, at `consInv_alloc`'s state, is at `⟨0, 0, 0, false⟩` when `γA.m0 = (0, 0)`. -/
theorem thr_fresh (γA : ApplyNames) (h : γA.m0 = (W64 0, W64 0)) :
    applyThread (GF := GF) γA ⟨γA.m0.1, γA.m0.1, W64 0, false⟩ ⊢
      applyThread γA ⟨W64 0, W64 0, W64 0, false⟩ := by
  rw [h]

end defs

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`run`'s snapshot contract from the application's token** (D17d, 2026-10-18; until then the
construction's residual `srvBuildGap`): the wrapper's `raftStorage` field holds the storage `ms`,
and `ms.Snapshot()` -- `MemoryStorage.Snapshot.spec` with the "no snapshot taken yet" token
`memSnapNone` (2026-10-30, the repair; until then the application's snapshot token) -- returns the
empty snapshot (index and term `0`), whole (metadata and conf state set), frozen. PENDING (Stage F,
reported): `Snapshot.spec` admits `ErrSnapshotTemporarilyUnavailable` for any storage, on which
`run` panics; the bare `MemoryStorage` never returns it, but its spec does not say so. -/
theorem rnSnapOnce_of_tok (wp_Snapshot : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (E : RNEnv GF) (γ : RNNames GF) (r ms0 : Loc) (γs : MemStorNames) (Hms0 : γ.ms = ms0) (hboot : γ.snap0 = 0) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      isRaftNode E γ r -∗ srvAttachedMem ms0 γs γ.node.cl γ.key E.γr.cursor γ.nl γ.snap0 -∗ memSnapNone γs memSnapEmpty -∗ monoNatAuthOwn E.γr.cursor 1 0 -∗
      ∃ ms : Loc, rnRaftStorageAddr r ↦□ ms ∗ rnSnapOnce (MemStorReg.memStorRegName (GF := GF)) γ.node.cl γ.key ms γs (W64 0) (W64 0) E.γr.cursor γ.nl γ.snap0 := by
  subst Hms0
  iintro #Hpkg #Hrn #Hinv Hnone Hcursor
  ihave #Hinv0 := Hinv
  iunfold srvAttachedMem at Hinv
  icases Hinv with ⟨%pin, -, -, #Hinv⟩
  iunfold memStorInvT at Hinv
  ihave #Hrn' := Hrn
  iunfold isRaftNode at Hrn'
  iNamed Hrn'
  subst Hmsγ
  iexists γ.ms
  iframe Hms
  iunfold rnSnapOnce
  iintro %Φ HΦ
  ihave #Hraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hinit := isInitialized_access $$ Hraft
  iunfold isInitialized at Hinit
  iNamed Hinit
  ihave #Hc0 := memCompacted_zero (GF := GF) γs
  iapply wp_fupd
  wp_apply wp_Snapshot γ.ms γs (memStorJT γ.node.cl γ.key (srvStoredOrigin γ.node.cl E.γr.cursor pin γ.snap0)) none 0 (some memSnapEmpty) _
    $$ [$Hraft $Hc0 Hnone $ErrSnapUnavail] as %snap %err ⟨Hnone, %Herr, %sv, Hw, %Hsv, -⟩
  · isplitr [Hnone]
    · iapply memStorAt_none_intro $$ Hinv
      iempintro
    simp only; iexact Hnone
  imod ownSnapW_persist $$ Hw with ⟨%pm, %pc, %Hnn, #Hsn, #Hpm, #Hpc, #Hcs⟩
  imodintro
  have Hsv0 := Hsv.2 _ rfl
  subst Hsv0
  subst Herr
  iapply HΦ $$ %snap %pm %pc %memSnapEmpty [] Hsn Hpm Hpc [] [Hnone] [] Hcursor
  · ipureintro
    exact ⟨rfl, rfl, Hnn.1, Hnn.2, by simp [hboot]⟩
  · iapply (epCsOk_of_csOptA _ memSnapEmpty.Metadata'.ConfState'
      (by simp [storage.csIdCount, memSnapEmpty])) $$ Hcs
  · iexact Hnone
  · iexact Hinv0

end snap

section transport
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The `*rafthttp.Transport` `t` as an interface. -/
abbrev transportIface (t : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport.ty) #t

/-- The names a server's transport is fixed to (`srvTrKey`): the server `s` (whose `lgMu` readers
the transport's calls into `Raft` borrow, `srvLgReader`), the transport `t`, and the transport's
member, snapshot directory, lock's records and (2026-12-28) snapshot receives' tickets. -/
abbrev SrvKey := Loc × Loc × w64 × GName × GName × GName × GName

/-- The transport's names of a key (those of its reader's tokens; the others are placeholders). -/
abbrev SrvKey.trN (x : SrvKey) : TrN GF :=
  ⟨x.2.2.1, x.2.2.2.1, srvLgReader x.1, x.2.2.2.2.1, x.2.2.2.2.2.1, [], x.2.2.2.2.2.2, x.2.2.2.2.2.2,
    1⟩

/-- **The raft loop's key to the transport's `Send`** (rafthttp stage 6d, 2026-10-24, the user's
choice: the raft loop holds one of the transport's lock's reader tokens): the server's transport's
names, fixed for good under the name `γk` (a discarded element of a ghost map, `SrvKey`), and a
reader's token of that transport. The raft node's environment (`srvEr`) is built before the server
and its transport exist, so its `S` is this key, of a name `NewServer` allocates first
(`srvSendKey_alloc`) and fixes once the transport is started (`srvSendKey_fix`). -/
def srvTrKey (γn : NetNames GF) (γk : GName) : IProp GF :=
  iprop(∃ x : SrvKey, ghostMapElem γk () DFrac.discard x ∗ transportTok γn x.2.1 (SrvKey.trN x))

/-- (2026-11-05, R2b-3d stage 5c) **The right to stop the keyed server's transport** (the server's
raft environment's `ST`, as `srvTrKey` is its `S`, for the same reason: the environment is built
before the server): the transport of the server the key `γk` names, live (`srvTrStop`). The apply
thread hands it over at the shutdown, with the key's server (`srvTrKeyOf`, `srvTrStopK_of`). -/
def srvTrStopK (γk : GName) : IProp GF :=
  iprop(∃ x : SrvKey, ghostMapElem γk () DFrac.discard x ∗ srvTrStopAt x.1 x.2.2.2.1)

/-- (R2b-3d stage 5c) **The key `γk` names the server `s`** (persistent; `NewServer` posts it), (2026-12-28) member `id`
of the cluster `γ`, with its snapshot directory. -/
def srvTrKeyOf (γ : SrvRaft) (id : w64) (s : Loc) (γk : GName) : IProp GF :=
  iprop(∃ x : SrvKey, ghostMapElem γk () DFrac.discard x ∗ ⌜x.1 = s ∧ γ.snapLoc id = some x.2.2.2.1⌝)

instance srvTrKeyOf_persistent (γ : SrvRaft) (id : w64) (s : Loc) (γk : GName) :
    Persistent (srvTrKeyOf (GF := GF) γ id s γk) := by
  unfold srvTrKeyOf; infer_instance

/-- The stop right of the keyed server's transport, from the server's (the shutdown's). -/
theorem srvTrStopK_of (γ : SrvRaft) (id : w64) (s : Loc) (γk : GName) :
    srvTrKeyOf (GF := GF) γ id s γk ∗ srvMemberIDAddr s ↦□ id ∗ srvTrStop γ s ⊢ srvTrStopK γk := by
  iintro ⟨#Hk, #Hid, Hs⟩
  iunfold srvTrKeyOf at Hk
  icases Hk with ⟨%x, #Hx, %Hxs⟩
  iunfold srvTrStopK
  iexists x
  iframe Hx
  iunfold srvTrStop at Hs
  icases Hs with ⟨%lid, %γd, #Hid', %hγd, Hs⟩
  icombine Hid Hid' gives %hid
  obtain ⟨h1, h2⟩ := Hxs
  have h3 : x.2.2.2.1 = γd := by
    first | (rw [← hid, h2] at hγd; exact Option.some.inj hγd) | (rw [← hid.2, h2] at hγd; exact Option.some.inj hγd)
  rw [h1, h3]
  iexact Hs

/-- The key's name, allocated, the transport's names not yet fixed. -/
theorem srvSendKey_alloc :
    ⊢ |==> ∃ γk : GName, ghostMapAuth (GF := GF) γk 1 (∅ : GMap Unit SrvKey) := by
  imod ghost_map_alloc_empty (GF := GF) (K := Unit) (V := SrvKey) with ⟨%γk, Hk⟩
  imodintro
  iexists γk
  iexact Hk

/-- The key's name fixed to the server `s`'s transport `t` with the names `c` (once). -/
theorem srvSendKey_fix (γk : GName) (s t : Loc) (c : TrN GF) :
    ⊢ ghostMapAuth (GF := GF) γk 1 (∅ : GMap Unit SrvKey) ==∗
      ghostMapElem γk () DFrac.discard (s, t, c.lid, c.γd, c.γs, c.γr, c.γv) := by
  iintro Hk
  imod ghost_map_insert_persist () (s, t, c.lid, c.γd, c.γs, c.γr, c.γv) rfl $$ Hk with ⟨-, Hx⟩
  imodintro
  iexact Hx

/-- A reader's token of the fixed transport is the key. -/
theorem srvTrKey_of_trTok (γn : NetNames GF) (γk : GName) (s t : Loc) (c : TrN GF)
    (hR : c.R = srvLgReader s) :
    ghostMapElem γk () DFrac.discard (s, t, c.lid, c.γd, c.γs, c.γr, c.γv) ∗ transportTok γn t c ⊢
      srvTrKey γn γk := by
  iintro ⟨#Hk, Htok⟩
  iunfold srvTrKey
  iexists (s, t, c.lid, c.γd, c.γs, c.γr, c.γv)
  iframe Hk
  obtain ⟨lid, γd, R, γs, γr, L, γv, γf, q0⟩ := c
  simp only at hR
  subst hR
  iunfold transportTok at Htok
  iunfold transportTok
  iexact Htok

/-- **The network's transport, with the key** (stage 6d): a transport whose `Send` borrows a
reader's token of the transport fixed under `γk` borrows the key. -/
theorem netTransport_of_key (γn : NetNames GF) (lid : w64) (tr : GoInterface) (γk : GName)
    (s t : Loc) (c : TrN GF) (hR : c.R = srvLgReader s) (TS : IProp GF) :
    ⊢ ghostMapElem γk () DFrac.discard (s, t, c.lid, c.γd, c.γs, c.γr, c.γv) -∗
      netTransport γn lid tr (transportTok γn t c) TS -∗ netTransport γn lid tr (srvTrKey γn γk) TS := by
  iintro #Hk #Htr
  iunfold netTransport at Htr
  icases Htr with ⟨%ti, %Hti, #Hsend, #Hstop, #Hsnap⟩
  iunfold netTransport
  iexists ti
  isplitr
  · ipureintro; exact Hti
  isplitr
  · imodintro
    iintro %sl %msL %Φ !> ⟨Hsl, Hms, HS⟩ HΦ
    iunfold srvTrKey at HS
    icases HS with ⟨%x, #Hx, Htok⟩
    ihave %Heq := ghostMapElem_agree () γk DFrac.discard DFrac.discard _ _ $$ Hk Hx
    subst Heq
    ihave Htok' : transportTok γn t c $$ [Htok]
    · obtain ⟨lid', γd, R, γs, γr, L, γv, γf, q0⟩ := c
      simp only at hR
      subst hR
      iunfold transportTok at Htok
      iunfold transportTok
      iexact Htok
    wp_apply Hsend $$ [Hsl Hms Htok'] as Htok
    · iframe
    iapply HΦ
    iapply srvTrKey_of_trTok γn γk s t c hR $$ [Htok]
    iframe #
    iexact Htok
  isplitr
  · iexact Hstop
  · iexact Hsnap

/-- **No one may stop it** (D43 M5e, 2026-10-26): a network transport whose `Stop` asks nothing
it is given (`False`), the static server's raft wrapper's (its transport frozen, the stop token
the apply thread's, `srvApRes`; M6 hands it to the wrapper). -/
theorem netTransport_noStop (γn : NetNames GF) (lid : w64) (tr : GoInterface) (T TS : IProp GF) :
    netTransport (GF := GF) γn lid tr T TS ⊢ netTransport γn lid tr T iprop(False) := by
  iintro #Htr
  iunfold netTransport at Htr
  icases Htr with ⟨%ti, %Hti, #Hsend, #Hstop, #Hsnap⟩
  iunfold netTransport
  iexists ti
  isplitr
  · ipureintro; exact Hti
  iframe Hsend Hsnap
  iintro !> %Φ !> Hf -
  iexfalso; iexact Hf

/-- **The raft wrapper's transport from the network's** (D21 M2): an environment whose messages
carry their bundle from the member `lid` (`E.M m` gives `netBundle`) can send them through it. -/
theorem isRNTransport_of_net (γn : NetNames GF) (lid : w64) (E : RNEnv GF) (tr : GoInterface) :
    ⊢ □ (∀ m : Loc, E.M m -∗ netBundle γn.N lid m) -∗ netTransport γn lid tr E.S E.ST E.SB -∗
      isRNTransport E tr := by
  iintro #HM #Htr
  iunfold netTransport at Htr
  icases Htr with ⟨%ti, %Hti, #Hsend, #Hstop, -⟩
  iunfold isRNTransport
  iexists ti
  isplitr
  · ipureintro; exact Hti
  isplitr
  · imodintro
    iintro %sl %msL %Φ !> ⟨Hsl, Hms, HS⟩ HΦ
    wp_apply Hsend $$ [HS Hsl Hms] as HS
    · iframe HS Hsl
      iapply BigSepL.bigSepL_impl $$ Hms
      imodintro
      iintro %k %m %_ Hm
      iunfold rnMsgOk at Hm
      icases Hm with ⟨%to, %ty, -, HEM⟩
      iapply HM $$ HEM
    iapply HΦ
    iexact HS
  · iexact Hstop


/-- **The dynamic mode's hand-off** (D43 M5c, the user's (A)): with the transport's live right as
the raft wrapper's stop right (`E.ST`, carried by `stopped`), a started transport's network view
(`trState_net`: `Stop` takes the live right, `Stop_live`) is the raft wrapper's transport; the live
right itself goes to the apply thread, which hands it to `raftNode.stop` when `run` returns (M6).
The static server freezes instead (`E.ST = True`, `trFrozen_net`). -/
theorem isRNTransport_of_live (γn : NetNames GF) (lid : w64) (E : RNEnv GF) (tr : GoInterface)
    (t : Loc) (c : TrN GF) (hST : E.ST = iprop(∃ rs : trIds, trLive γn t c rs)) :
    ⊢ □ (∀ m : Loc, E.M m -∗ netBundle γn.N lid m) -∗
      netTransport γn lid tr E.S iprop(∃ rs : trIds, trLive γn t c rs) E.SB -∗ isRNTransport E tr := by
  iintro #HM #Htr
  rw [← hST] at *
  iapply isRNTransport_of_net γn lid E tr $$ HM Htr

end transport

section transportStop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (2026-11-05, R2b-3d stage 5c) **The server's transport, its `Stop` taking the keyed server's
stop right** (`srvTrStopK γk`): the key fixed to the server `s` and its transport `t` (`srvSendKey_fix`),
`t` installed in `s`'s raft wrapper; the right names `t` (the key's and the field's agreement), and
`Stop_live` takes its live right at any names. -/
theorem netTransport_srvTrStop
    (hPeerStop : rafthttp.peer.stop.spec (GF := GF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := GF) (hG := hG))
    (γn : NetNames GF) (lid : w64) (γk : GName) (x : SrvKey) (s t : Loc) (hs : x.1 = s)
    (ht : x.2.1 = t) (T TS TB : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
        ghostMapElem γk () DFrac.discard x ∗
        srvTransportAddr s ↦□ srvTrIface t ∗ netTransport γn lid (transportIface t) T TS ∗
        □ (snapDirShr x.2.2.2.1 (1 : Qp).half.half.half -∗ TB) ⊢
      netTransport γn lid (transportIface t) T (srvTrStopK γk) TB := by
  iintro ⟨#Hpkg, #Hkx, #Ht, #Htr, #HTB⟩
  iunfold netTransport at Htr
  icases Htr with ⟨%ti, %Hti, #Hsend, -, #Hsnap⟩
  iunfold netTransport
  iexists ti
  isplitr
  · ipureintro; exact Hti
  iframe Hsend Hsnap
  unfold transportIface interface.mkOk at Hti
  cases Hti
  iintro !> %Φ !> HS HΦ
  iunfold srvTrStopK at HS
  icases HS with ⟨%x', #Hx', HS⟩
  ihave %Hxx := ghostMapElem_agree () γk DFrac.discard DFrac.discard _ _ $$ Hkx Hx'
  subst Hxx
  rw [hs]
  iunfold srvTrStopAt at HS
  icases HS with ⟨%t', %γn', %c, %rs, #Ht', ⟨Hl, Hback⟩, %hcγ⟩
  icombine Ht Ht' gives %Heq
  have Heq' : t = t' := by
    unfold srvTrIface interface.mkOk at Heq
    simp only [GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at Heq
    exact go.intoVal_inj Heq.2
  subst Heq'
  wp_apply (rafthttp.Transport.Stop_live hPeerStop hRemoteStop γn' t c rs) $$ [Hl]
  · iexact Hl
  iintro Hsh
  iapply HΦ
  iapply HTB
  iunfold srvTrBack at Hback
  icases Hback with %hq
  rw [← hcγ, ← hq]
  iexact Hsh

end transportStop

end EtcdGrove
end Perennial
