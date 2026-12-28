/-
`bootstrapCluster(cfg, bwal, prt)` (`bootstrap.go:330-345` at the etcd pin `edc800c6f`, through
`bootstrapNewClusterNoWAL`, `:379-414`; names-only, a callee of `bootstrap`'s proof, `?` in the
server's link until stage 2 proves it). Lean-first; claim #34, stage 3 (2026-11-23),
`notes/bootstrap-proof-plan.md` §7.3. Its vocabulary: `Proof/.../etcdserver/BootParts.lean`
(`clusterBuilt`) and `BootValues.lean` (`bootGo`); (bootstrap restart S4-B, 2026-12-02: one spec for Go's
first-start case, `bwal == nil`, and its restart case, `bwal.haveWAL`, through `bootstrapClusterWithWAL`)
`BootRestartParts.lean` (`bootFs.memberProbe`, `clusterBuiltR`). `bootstrapCluster.spec_fresh` restates
the first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSrc
public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootNet

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapCluster(cfg, w, prt)`**, by Go's case on the WAL record `w`:

* **`w == nil`, a first start of a new cluster**: for a configuration `bootCfgFresh` covers
  (`NewCluster`, no discovery) whose initial cluster's URLs are plain (`bootGo.bootURLsPlain U`, where
  `URL.String()` is `bootGo.urlStr`), with its URLs read-only (`bootCfgRO`), the round tripper `rafthttp.NewRoundTripper` makes
  (`transport.peerRtOk`), and the other members' peer addresses set up on some network `H` (`bootNetOk`:
  `isMemberBootstrapped` GETs their `/members`; hNS H7, N5, 2026-12-08, the ledger's entry of that date): an error, or the record `bc` with this member's id
  `bootGo.id` (`bootOk`'s `Hid`), no remotes (`Hrms Hrmsi Hrms0`), the initial cluster's facts
  (`bootGo.membersOk`), and the cluster as `NewClusterFromURLsMap` leaves it (`clusterBuilt`: owned field
  by field, not yet shared).

  Why it is true of Go: `bwal == nil && cfg.NewCluster` (`:334`) calls `bootstrapNewClusterNoWAL`.
  `VerifyBootstrap()` (`config.go`) errors unless the configuration's name is an entry
  (`hasLocalMember`) and the URLs are consistent; `NewClusterFromURLsMap` (`cluster.go:79-94`) builds
  `NewCluster`'s literal and one `NewMember(name, urls, token, nil)` per entry (`computeMemberID`, so the
  ids are `bootGo.memberID` of the URLs' strings, which for plain URLs are `bootGo.urlStr`), erroring on
  a repeated or zero id (so on success `membersOk`), and `genID()` sets `cid` to `bootGo.cid`;
  `MemberByName(cfg.Name)` (`:387`) is the configuration's entry, so `m.ID` is `bootGo.id`;
  `isMemberBootstrapped` (`:388`) GETs the other members' `/members` through `prt` and errors if one
  answers with this member already in it; `ShouldDiscover()` is false (`bootCfgFresh`). The record
  `&bootstrappedCluster{remotes: nil, cl, nodeID: m.ID}` (`:409-413`).
* **`w != nil` with `w.haveWAL`, a restart**: `bootstrapClusterWithWAL.spec` at the WAL record's metadata
  `w.meta` (`mt`), with the data directory shorter than `2^60` bytes, a dedicated WAL directory set and
  the member directory's probe name: an error, or a new record `bc` naming the WAL's member (`bc.nodeID'`
  the metadata's node id: `bootOkR`'s `Hid`), with no remotes, its cluster as `clusterBuiltR` says (no
  members, the metadata's ids, owned field by field), and the probe name free again; the WAL record and
  its metadata given back, the round tripper not used.

  Why it is true of Go: the switch's first two cases are `bwal == nil && ...` (false; `&&` does not read
  `cfg.NewCluster`), its third `bwal != nil && bwal.haveWAL`, so `bootstrapClusterWithWAL(cfg,
  bwal.meta)`, whose error is returned with a nil record. -/
abbrev bootstrapCluster.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (U : BootURLs) (H : http.HttpNet GF)
    (prt : GoInterface) (dq : DFrac) (bw : bootstrappedWAL) (dqm : DFrac) (mt : snapshotMetadata),
  -- (claim #34, stage 2, 2026-11-25, the ledger's entry of that date) `crypto/sha1.Sum`'s environment
  -- premise, and the initial cluster's ids distinct (`NewClusterFromURLsMap`'s)
  (w = null → bootCfgFresh cfg U ∧ bootGo.bootURLsPlain U ∧
    crypto.fips140.GodebugFips140Off ∧ bootGo.initMapOk U cfg.InitialClusterToken') →
  (w ≠ null → bw.haveWAL' = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (if w = null then bootCfgRO cfg U ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U
      else ⌜cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' ≠ []⌝ ∗
        bootFs.memberProbe (path.joinModel [cfg.DataDir', go!"member"]) ∗
        w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt) }}
    (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #w)) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
      if w = null then
        ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ bc : bootstrappedCluster, c ↦ bc ∗
          ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
          clusterBuilt bc.cl' U cfg
      else
        w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        bootFs.memberProbe (path.joinModel [cfg.DataDir', go!"member"]) ∗
        ∃ bc : bootstrappedCluster, c ↦ bc ∗
          ⌜bc.nodeID' = mt.nodeID' ∧ bc.remotes' = slice.nil⌝ ∗
          clusterBuiltR bc.cl' cfg mt.nodeID' mt.clusterID') }}

/-- **The first start's case of `bootstrapCluster.spec`** (`w = nil`), in the shape `bootstrap`'s first
start uses. -/
theorem bootstrapCluster.spec_fresh (h : bootstrapCluster.spec (GF := GF) (hG := hG)) :
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (H : http.HttpNet GF)
      (prt : GoInterface),
    bootCfgFresh cfg U → bootGo.bootURLsPlain U →
    crypto.fips140.GodebugFips140Off → bootGo.initMapOk U cfg.InitialClusterToken' →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U }}
      (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #(null : Loc))) (Val #prt))
    {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
        ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ bc : bootstrappedCluster, c ↦ bc ∗
          ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
          clusterBuilt bc.cl' U cfg }} := by
  intro cfg U H prt Hfresh HU Hfips HiOk
  have h' := h cfg null U H prt (DFrac.own 1) (zero_val bootstrappedWAL) (DFrac.own 1)
    (zero_val snapshotMetadata)
    (fun _ => ⟨Hfresh, HU, Hfips, HiOk⟩) (fun hn => absurd rfl hn)
  simp only [↓reduceIte] at h'
  exact h'

/-- `spec_fresh`'s statement with `Er` of the error (`Spec/errors/ErrOf.lean`; p2-su-err). -/
abbrev bootstrapCluster.specFreshErr (Er : GoInterface → IProp GF) : Prop :=
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (H : http.HttpNet GF)
      (prt : GoInterface),
    bootCfgFresh cfg U → bootGo.bootURLsPlain U →
    crypto.fips140.GodebugFips140Off → bootGo.initMapOk U cfg.InitialClusterToken' →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U }}
      (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #(null : Loc))) (Val #prt))
    {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
        Er err ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ bc : bootstrappedCluster, c ↦ bc ∗
          ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
          clusterBuilt bc.cl' U cfg }}

/-- **The first start with the members given or discovered** (`bootstrapNewClusterNoWAL.specSrcErr`): `specFreshErr` is the
case `U0 = U` with no discovery endpoints. -/
abbrev bootstrapCluster.specFreshSrcErr (Er : GoInterface → IProp GF) (D : Prop) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U0 U : BootURLs) (H : http.HttpNet GF)
    (prt : GoInterface),
  bootCfgNew cfg U0 → (cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len ≠ W64 0 → D) → bootGo.bootURLsPlain U0 →
  crypto.fips140.GodebugFips140Off → bootGo.initMapOk U0 cfg.InitialClusterToken' →
  bootGo.initMapOk U cfg.InitialClusterToken' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U0 ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U0 ∗ bootSrc cfg U0 U }}
    (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #(null : Loc))) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err); bootSrc cfg U0 U ∗
      (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
        clusterBuilt bc.cl' U cfg) }}

/-- Without discovery, `specFreshSrcErr` is `spec`'s first start. -/
theorem bootstrapCluster.specFreshSrcErr_of (h : bootstrapCluster.spec (GF := GF) (hG := hG)) :
    bootstrapCluster.specFreshSrcErr errNe False (GF := GF) (hG := hG) := by
  intro cfg U0 U H prt Hnew HD HU Hfips HiOk _
  have hend : cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0 := Classical.byContradiction HD
  iintro %Φ ⟨#Hpkg, #H1, #H2, #H3, #H4, Hsrc⟩ HΦ
  iunfold bootSrc at Hsrc
  icases Hsrc with (%Hown | Hdisc)
  rotate_left
  · iunfold bootDisc at Hdisc
    icases Hdisc with ⟨%srv, %u, %au, %eps, %V, %P, %dqs, %dqa, %γ, %dup, %size, %Hok, -⟩
    have := Hok.eps
    rw [hend] at this
    exact absurd this (by decide)
  obtain ⟨-, rfl⟩ := Hown
  iapply (bootstrapCluster.spec_fresh h cfg U0 H prt ⟨Hnew.1, hend, Hnew.2.1, Hnew.2.2⟩ HU Hfips HiOk) $$ []
  · iframe #
  inext
  iintro %c %err Hres
  iapply HΦ
  isplitl []
  · iapply bootSrc_own cfg U0 hend
  iexact Hres

/-- I-B. Restart mode of `bootstrapCluster`, carrying the same handle as its WAL callee. -/
abbrev clusterRun (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF) : Prop :=
  ∀ (w : Loc) (prt : GoInterface) (dq : DFrac)
    (bw : bootstrappedWAL) (dqm : DFrac) (mt : snapshotMetadata)
    (hw : w ≠ null) (Hhw : bw.haveWAL' = true),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
       zapLoggerOk cfg.Logger' ∗ ⌜cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' ≠ []⌝ ∗
       Q ∗ w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt }}
      (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #w)) (Val #prt))
    {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
       w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt ∗
       (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ Q ∗
         ∃ bc : bootstrappedCluster, c ↦ bc ∗
           ⌜bc.nodeID' = mt.nodeID' ∧ bc.remotes' = slice.nil⌝ ∗
           clusterBuiltR bc.cl' cfg mt.nodeID' mt.clusterID') }}

/-- `clusterRun` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text (p2-su-err). -/
abbrev clusterRunErr (Er : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF) : Prop :=
  ∀ (w : Loc) (prt : GoInterface) (dq : DFrac)
    (bw : bootstrappedWAL) (dqm : DFrac) (mt : snapshotMetadata)
    (hw : w ≠ null) (Hhw : bw.haveWAL' = true),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
       zapLoggerOk cfg.Logger' ∗ ⌜cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' ≠ []⌝ ∗
       Q ∗ w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt }}
      (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #w)) (Val #prt))
    {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
       w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt ∗
       (Er err ∨ ⌜err = GoInterface.nil⌝ ∗ Q ∗
         ∃ bc : bootstrappedCluster, c ↦ bc ∗
           ⌜bc.nodeID' = mt.nodeID' ∧ bc.remotes' = slice.nil⌝ ∗
           clusterBuiltR bc.cl' cfg mt.nodeID' mt.clusterID') }}

end spec

end EtcdGrove
end Perennial
