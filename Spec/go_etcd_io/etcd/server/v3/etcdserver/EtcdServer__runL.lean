/- Lean-first (no Rocq counterpart).

`(*EtcdServer).run()` at the start mode (d4-hsc P10 piece 1, 2026-12-11; the P10 plan, #92 7608364206, row 5):
`EtcdServer.run.spec` with `isServerRunCL lent` (the snapshot path's resources `srvSnapOwnL lent`, the stop's slot
`srvStop.slotL lent`) and the done channel announcing the stop's image at the mode (`srvDoneInvG (srvStopImgL IL lent …)`:
the stopped member's image at `none`, the crash stop's leftovers `IL L …` at a lent start). At `none` it is `run.spec`
(`EtcdServer.run.spec_of_specL`, `EtcdServer__runL.lean`'s proof module).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunResL

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.run()` at the start mode `lent`** (see the file header; `run.spec`'s text otherwise). -/
abbrev EtcdServer.run.specL (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF)
    (lent : Option (SrvLent GF)) : Prop :=
  ∀ (K : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (C : AuthC) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF) (γg : GoNames)
    (γcx : context.ContextNames) (γd : ChanNames) (v : RunFields) (b : GoInterface)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (dd : GoString) (c : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜E.authMode = C.mode ∧ receiptBound GF ≤ 2 ^ 48⌝ ∗
      isServerRunCL lent C s γ ci TM E ρ γr Er γn γg γcx γd v b ai₀ at₀ c₀ x₀ (srvStopReqK K s E ρ dd γn.wal.stop)
        (srvDoneInvG (srvStopImgL IL lent ρ γn dd) c) (rnWalTokLM K γn (srvRAddr s)) ∗ threadTok }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"run")) (Val #()))
  {{ RET #(); threadTok }}

end spec

end EtcdGrove
end Perennial
