/-
`newGatewayStartCommand` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.newGatewayStartCommand
public import Spec.github_com.spf13.pflag.FlagSet__BoolVar
public import Spec.github_com.spf13.pflag.FlagSet__DurationVar
public import Spec.github_com.spf13.cobra.Command__Flags
public import Spec.github_com.spf13.pflag.FlagSet__StringSliceVar
public import Spec.github_com.spf13.pflag.FlagSet__StringVar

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

theorem etcdmain.newGatewayStartCommand.wp_proof
    (wp_BoolVar : pflag.FlagSet.BoolVar.spec (GF := GF) (hG := hG))
    (wp_DurationVar : pflag.FlagSet.DurationVar.spec (GF := GF) (hG := hG))
    (wp_Flags : cobra.Command.Flags.spec (GF := GF) (hG := hG))
    (wp_StringSliceVar : pflag.FlagSet.StringSliceVar.spec (GF := GF) (hG := hG))
    (wp_StringVar : pflag.FlagSet.StringVar.spec (GF := GF) (hG := hG)) :
    etcdmain.newGatewayStartCommand.spec (GF := GF) (hG := hG) := by
  wp_start as H
  iunfold etcdmain.gatewayVars at H
  icases H with ⟨⟨%v0, G0⟩, ⟨%v1, G1⟩, ⟨%v2, G2⟩, ⟨%v3, G3⟩, ⟨%v4, G4⟩, ⟨%v5, G5⟩, ⟨%v6, G6⟩⟩
  try wp_auto
  ihave Hcmd := cobra.ownCommand_new _ _ ⟨rfl, rfl⟩ rfl rfl rfl $$ cmd
  wp_apply wp_Flags $$ [$Hcmd] as %f0 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G0] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f1 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G1] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f2 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G2] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f3 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G3] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f4 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G4] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_slice_literal (V := GoString) [go!"127.0.0.1:2379"]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  try wp_auto
  wp_apply wp_Flags $$ [$Hcmd] as %f5 ⟨Hset, Hback⟩
  wp_apply wp_StringSliceVar _ _ _ _ _ _ _ _ (DFrac.own 1) (by decide) (by unfold csv.fits; decide) $$ [$Hset $G5 $Hsl] as ⟨Hset, -, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f6 ⟨Hset, Hback⟩
  wp_apply wp_DurationVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G6] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  iapply HΦ
  iexact Hcmd

end proof

end EtcdGrove
end Perennial
