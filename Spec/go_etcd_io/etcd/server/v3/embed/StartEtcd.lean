/-
`embed.StartEtcd` (`server/embed/etcd.go:110`). (p2-su-start, 2026-12-25) Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartReady
public import Proof.go_etcd_io.etcd.server.v3.verify.Env

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`StartEtcd(inCfg)`**, of a configuration that is valid again (`hvalid`: `I c` is what its owner holds) and ready (`hready`), whose owner keeps
`T c` through the call, and with `ETCD_VERIFY` unset (`hverify`: at an error, `Close` would check the data directory): it returns the running `Etcd`, or no `Etcd` and an error, of a listener (`errReadable`) or of `NewServer` (`Er`). -/
abbrev embed.StartEtcd.spec (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Ac : _root_.Perennial.net.url.URL → IProp GF)
    (Er : GoInterface → IProp GF) (G W : Loc → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30 - 1)] (ec : Loc) (c : Config) (I T : Config → IProp GF) (D : Config → embed.StartIn),
  (hverify : etcdVerifyUnset (hG := hG)) →
  (hvalid : ∀ c : Config,
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ I c }}
      (App (Val (ec @!! go.GoType.PointerType Config.ty @!! go!"Validate")) (Val #()))
    {{ (c' : Config), RET #GoInterface.nil; I c' }}) →
  (hready : ∀ c : Config, I c ⊢ |={⊤}=> ec ↦ c ∗ embed.startReady (D c) c Ap Ac Er G ∗ T c) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ I c }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.StartEtcd)) (Val #ec))
  {{ (e : Loc) (err : GoInterface) (c' : Config), RET (PairV #e #err); ec ↦ c' ∗ T c' ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ srv : Loc, embed.etcdStarted (D c') c' e srv ∗ W srv) ∨
        (⌜e = null ∧ err ≠ GoInterface.nil⌝ ∗ (errReadable err ∨ Er err))) }}

end spec

end EtcdGrove
end Perennial
