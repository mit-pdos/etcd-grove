/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/Server/MasterServe.lean (run
gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

`(*Master).Serve()`: `http.Serve(master.l, nil)` on the master's listener, through Net's
`http.Serve.spec_rpc` (the net/http server on `DefaultServeMux`, which routes `defaultRPCPath` to
the master's net/rpc server: `masterOkDef`'s `muxRpc`), on the calling thread's token. Port: it
returns on a listener error (the lab's harness `Serve` never returned), so the master's `Serve`
returns `()` with nothing.
-/
module

public import Gryff.Proof.gryff.Server.MasterDefs
public import Gryff.Proof.gryff.src.masterlib.Base
public import Gryff.GeneratedProof.gryff.src.masterlib
public import Net.Spec.net.http.Serve
public import Net.Proof.net.rpc.HTTPPaths

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.gryff

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] [Perennial.gryff.model.GrN] [Perennial.gryff.GryffCfg]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [π : NetProtoGS] [sem : go.Semantics]
variable [mA : gryff.src.masterlib.Assumptions]
variable [net.rpc.Assumptions] [net.http.Assumptions] [RA : RpcHttpAddr GF]
variable (wp_Serve : net.http.Serve.spec_rpc (GF := GF) (hG := hG))

set_option goose.wp.extras true

include wp_Serve in
theorem masterlib.Master.Serve.wp_proof' (γ : GryffNames GF) (m : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.src.masterlib ∗ masterOkDef γ m ∗ threadTok }}
      (App (Val (m @!! go.GoType.PointerType gryff.src.masterlib.Master.ty @!! go!"Serve"))
        (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hok, Htok⟩
  unfold masterOkDef
  iNamed Hok
  wp_auto
  wp_apply (wp_Serve γ.rpc masterRpcLis net.rpc.defaultRPCPath li l
      net.rpc.litPattern_rpc net.rpc.defaultRPCPath_short) $$ [Htok]
  · iframe Hhttp Hhe Hlis Hon Hli Htok
    isplitr
    · ipureintro; exact Hth
    isplitr
    · iapply RA.rpcLisP_net $$ Hrl
    iapply muxRpc_mono _ _ _ _ _ (fun a ha => ha.2) $$ Hmux
  iintro %err -
  wp_auto
  wp_end

end proof

end Perennial.gryff
