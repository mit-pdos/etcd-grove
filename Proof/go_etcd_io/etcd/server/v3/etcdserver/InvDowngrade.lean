/-
**The server's `Downgrade`** (`server/etcdserver/v3_server.go`; #102 item 10, 2026-12-22): the clients' contract on a
request, what a success means, and what the server's methods read of the server. Lean-first (no Rocq counterpart).

**No downgrade is ever proposed here.** The KV invariant's log holds no `DowngradeInfoSet` (`clusterVerEntryOk`,
`apply.rqOk`), and none is needed: no client asks for a version its cluster may be downgraded to (`srvDgReqOk`), and no
downgrade record is ever enabled (`version.dgRecOk`), so the manager calls neither `DowngradeEnable` nor `DowngradeCancel`
of the server. These two methods of `serverVersionAdapter` have no spec: whoever verifies a real downgrade adds them, when
the log admits the entry.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.ManagerDefs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section pure
variable [GooseExts]

/-- **The version string `v` names a version that a cluster of this deployment may be downgraded to**: `major.(minor - 1)`
of a version the cluster can have (`apply.clusterMMOk`: `3.0`, or this server's). At this pin that is `3.7`, and
`3.18446744073709551615` (`3.0`'s minor less one, wrapped). -/
def srvDgAllowed (v : GoString) : Prop :=
  ∃ cv, apply.clusterMMOk cv ∧ version.dgVersion v = some (cv.major', cv.minor' - W64 1)

/-- **The clients' contract on a downgrade request**: an `ENABLE` (`1`) does not name a version the cluster may be
downgraded to. Nothing is asked of a `VALIDATE` (`0`), a `CANCEL` (`2`), or an action etcd does not know, nor that the
version parses. -/
def srvDgReqOk (c : DowngradeReqC) : Prop := c.action = W32 1 → ¬ srvDgAllowed c.version

/-- **What a success of the request `c` means**, under the contract: a `VALIDATE` of a version the cluster may be
downgraded to, or a `CANCEL`, about which it says nothing (etcd answers a failed cancellation with success,
`issues/etcd-downgrade-cancel-reports-success.md`). An `ENABLE` never succeeds. -/
def srvDgOk (c : DowngradeReqC) : Prop :=
  (c.action = W32 0 ∧ srvDgAllowed c.version) ∨ c.action = W32 2

/-- `srvDgAllowed`, computed: the string's `major.minor` is `3.0`'s or this server's with one less minor. -/
theorem srvDgAllowed_iff (v : GoString) :
    srvDgAllowed v ↔ version.dgVersion v = some (W64 3, W64 0 - W64 1) ∨ version.dgVersion v = some (W64 3, W64 7) := by
  constructor
  · rintro ⟨cv, hcv, h⟩
    obtain ⟨h1, h2 | h2⟩ := apply.clusterMMOk_cases hcv
    · left; rw [h, h1, h2]
    · right; rw [h, h1, h2]; rfl
  · rintro (h | h)
    · exact ⟨⟨W64 3, W64 0, W64 0, go!"", go!"", go!""⟩, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨⟨W64 3, W64 8, W64 0, go!"", go!"", go!""⟩, Or.inr ⟨_, apply.parse_serverVersionStr, rfl, rfl⟩, h.trans (by show some (W64 3, W64 7) = some (W64 3, W64 8 - W64 1); decide)⟩

theorem version.dgVersion_36 : version.dgVersion go!"3.6" = some (W64 3, W64 6) := by
  unfold version.dgVersion semver.parse
  rw [show semver.parseFields go!"3.6" = some (W64 3, W64 6, W64 0, [], []) by decide]; rfl
theorem version.dgVersion_37 : version.dgVersion go!"3.7" = some (W64 3, W64 7) := by
  unfold version.dgVersion semver.parse
  rw [show semver.parseFields go!"3.7" = some (W64 3, W64 7, W64 0, [], []) by decide]; rfl
theorem version.dgVersion_38 : version.dgVersion go!"3.8" = some (W64 3, W64 8) := by
  unfold version.dgVersion semver.parse
  rw [show semver.parseFields go!"3.8" = some (W64 3, W64 8, W64 0, [], []) by decide]; rfl

/-- **The versions the workloads name, at this pin** (`3.8`): `3.6` is not a version the cluster may be downgraded to. A bump
of etcd's version breaks this or its neighbours, and the clients' versions must then be chosen again. -/
theorem srvDgAllowed_36 : ¬ srvDgAllowed go!"3.6" := by
  rw [srvDgAllowed_iff, version.dgVersion_36]; decide
/-- `3.8`, this server's own version, is not one either (`srvDgAllowed_36`). -/
theorem srvDgAllowed_38 : ¬ srvDgAllowed go!"3.8" := by
  rw [srvDgAllowed_iff, version.dgVersion_38]; decide
/-- `3.7` is one (`srvDgAllowed_36`). -/
theorem srvDgAllowed_37 : srvDgAllowed go!"3.7" := by
  rw [srvDgAllowed_iff, version.dgVersion_37]; exact Or.inr rfl

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What `Downgrade` reads of the server `s`** (persistent): its logger, its cluster and its read loop, read-only
fields. `srvDgView_of` gives it from the server's views. -/
def srvDgView (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop((∃ l : Loc, srvLgAddr s ↦□ l ∗ zapLoggerOk l) ∗
    (∃ cl : Loc, srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl ∗ clusterVersionMono cl) ∗
    ∃ rd : Loc, srvReadAddr s ↦□ rd ∗ isReadNotify rd γr)

instance srvDgView_persistent (s : Loc) (γr : ReadNames) : Persistent (srvDgView (GF := GF) s γr) := by
  unfold srvDgView; infer_instance

/-- **What a goroutine lends `Downgrade`**: a reader slot of the logger's lock, and one of the read loop's. -/
def srvDgTok (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop(srvLgReader s ∗ srvReadReader s γr)

/-- **The answer of a server's `Downgrade`**: `nil` and, if `ok`, an owned response without a header or unknown fields,
its version ASCII (`version.Cluster` of the cluster's); or no response and an error the request path reports. -/
def srvDgOut (ok : Prop) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil ∧ ok⌝ ∗ ∃ v : GoString, ⌜asciiStr v⌝ ∗ downgradeRespOwnC resp ⟨none, v, []⟩) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err))

/-- **The adapter `sv` of the server `s`** as an interface value: a `*serverVersionAdapter` whose embedded server is `s`. -/
def srvVersionAdapter (s : Loc) (sv : GoInterface) : IProp GF :=
  iprop(∃ va : Loc, ⌜sv = interface.mkOk (go.GoType.PointerType serverVersionAdapter.ty) #va⌝ ∗
    structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s)

instance srvVersionAdapter_persistent (s : Loc) (sv : GoInterface) : Persistent (srvVersionAdapter (GF := GF) s sv) := by
  unfold srvVersionAdapter; infer_instance

/-- `srvDgView` from the server's request and read views, and its cluster's `Version()` contract (`etcdhttp.verSrvOk`, which
a member already has for its `/version` handler). -/
theorem srvDgView_of (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServerReqM ρ.kv.au s E ρ ∗ isServerReadM on s E γr ∗
      (∃ cl : Loc, srvClusterAddr s ↦□ cl ∗ clusterVersionMono cl) ⊢ srvDgView (GF := GF) s γr := by
  iintro ⟨#Hreq, #Hrd, ⟨%cl, #Hcl', #Hmono⟩⟩
  ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hreq
  iunfold srvReqFieldsAtM at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, #Hisc, -⟩
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨#Hr, #Hrn, -, -, -, -, -, -, -, #Hlgf, #Hlgok, -⟩
  iunfold srvDgView
  isplitr
  · iexists v.lg; iframe #
  isplitr
  · ihave %hcl := typedPointsto_agree_wand _ _ _ _ _ $$ Hcl Hcl'
    subst hcl
    iexists rv.cluster; iframe #
  iexists v.read
  iframe Hr
  iExactEq Hrn; rfl

end defs

end EtcdGrove
end Perennial
