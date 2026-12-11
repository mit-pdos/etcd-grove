/- Lean-first (no Rocq counterpart).

`(*EtcdServer).start()` at the start mode (d4-hsc P10 piece 1, 2026-12-11; the P10 plan, #92 7608364206, row 6):
`EtcdServer.start.spec` with the construction premise at the mode (`isServerBuiltCL lent`: the snapshot path's resources
`srvSnapOwnL lent`, the stop's slot `srvStop.slotL lent`) and the stop right announcing the stop's image at the mode
(`srvStopRightG … (srvStopImgL IL lent …)`). At `none` it is `start.spec` (`EtcdServer.start.spec_of_specL`, in the proof
module).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL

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

/-- **`s.start()` at the start mode `lent`** (see the file header; `start.spec`'s text otherwise). -/
abbrev EtcdServer.start.specL (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF)
    (lent : Option (SrvLent GF)) : Prop :=
  ∀ (K : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (γa : auth.AuthNames) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF) (b : GoInterface)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧ receiptBound GF ≤ N + 1 ∧ ai₀ = W64 0⌝ ∗
      isServerBuiltCL lent (.on γa) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLM K γn (srvRAddr s)) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"start")) (Val #()))
  {{ RET #(); ∃ γw : GName, isServerReqM γr.kv.au s E { ρ with wait := γw } ∗
      isServerReadM γr.kv.au s E γr ∗ srvAuthLb s E ∗
      srvStarted s γr ρ Er.RQ (kvStM γr.kv.au γr.kv) ∗
      ∃ (γp : WTNames) (γg : GoNames), srvWTPool E γp ∗
        dghostVar γp.reg DFrac.discard (some γg.run) ∗ srvWgReaderAt s γg ∗
        ∃ dd : GoString, srvStopRightG s E ρ dd (srvStopImgL IL lent ρ γn dd)
          (srvStopReqK K s E ρ dd γn.wal.stop) }}

end spec

end EtcdGrove
end Perennial
