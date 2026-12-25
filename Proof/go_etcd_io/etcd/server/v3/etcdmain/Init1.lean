/-
`init.«1»` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.Init1
public import Spec.github_com.spf13.cobra.Command__AddCommand
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.newGRPCProxyCommand

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
variable [cobra_sem : _root_.Perennial.github_com.spf13.cobra.Assumptions]
variable [pflag_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

theorem etcdmain.init_1.wp_proof
    (wp_AddCommand : cobra.Command.AddCommand.spec (GF := GF) (hG := hG))
    (wp_newGRPCProxyCommand : etcdmain.newGRPCProxyCommand.spec (GF := GF) (hG := hG)) :
    etcdmain.init_1.spec (GF := GF) (hG := hG) := by
  intro root names
  wp_start as ⟨H, Hv, Hr⟩
  try wp_auto
  wp_apply wp_newGRPCProxyCommand $$ [$H] as %x %names' Hx
  wp_apply wp_slice_literal (V := Loc) [x]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  try wp_auto
  wp_apply wp_AddCommand $$ [$Hsl $Hr $Hx] as ⟨Hr, -⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
