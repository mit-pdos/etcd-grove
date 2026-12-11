/- Lean-first (no Rocq counterpart).

`(*EtcdServer).Start()` at the start mode (d4-hsc P10 piece 1, 2026-12-11; the P10 plan, #92 7608364206, row 6):
`EtcdServer.Start.spec` with `start.specL`'s construction premise (`isServerBuiltCL lent`) and stop right
(`srvStopRightG … (srvStopImgL IL lent …)`). At `none` it is `Start.spec` (`EtcdServer.Start.spec_of_specL`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MonitorsOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunOn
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

/-- **`s.Start()` at the start mode `lent`** (see the file header; `Start.spec`'s text otherwise). -/
abbrev EtcdServer.Start.specL (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF)
    (lent : Option (SrvLent GF)) : Prop :=
  ∀ (K : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (γa : auth.AuthNames) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF) (b : GoInterface)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧ receiptBound GF ≤ N + 1 ∧ ai₀ = W64 0⌝ ∗
      isServerBuiltCL lent (.on γa) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLM K γn (srvRAddr s)) ∗ threadTok ∗
      srvLgReader s ∗ srvLgReader s ∗
      -- (D19i part 2) the storage version monitor's backend access (`NewServer`'s)
      srvSVRes s E ∗
      -- (audit B4a, D19m) the hash and downgrade monitors off, and `monitorDowngrade`'s `lgMu`
      -- reader slot with (rdslot) `adjustTicks`'s transport slot and switch (`NewServer`'s
      -- `srvMonitorCfg`)
      srvMonitorsOff s ∗ srvMonitorRes s ∗
      -- (2026-10-23) `publishV3`'s right to close `readych` (`NewServer`'s)
      srvReadyCloser s E }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
  {{ RET #(); ∃ γw : GName, isServerReqM γr.kv.au s E { ρ with wait := γw } ∗
      isServerReadM γr.kv.au s E γr ∗ srvAuthLb s E ∗
      srvGoRes s ∗ srvLgReader s ∗ srvStartReaders s γr ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders - 1) (),
        ∃ n : Loc, srvLeaderChangedAddr s ↦□ n ∗ notifyReader n) ∗
      ∃ dd : GoString, srvStopRightG s E ρ dd (srvStopImgL IL lent ρ γn dd)
        (srvStopReqK K s E ρ dd γn.wal.stop) }}

end spec

end EtcdGrove
end Perennial
