/-
`newGRPCProxyStartCommand` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.newGRPCProxyStartCommand
public import Spec.github_com.spf13.pflag.FlagSet__BoolVar
public import Spec.github_com.spf13.pflag.FlagSet__DurationVar
public import Spec.github_com.spf13.cobra.Command__Flags
public import Spec.github_com.spf13.pflag.FlagSet__IntVar
public import Spec.github_com.spf13.pflag.FlagSet__StringSliceVar
public import Spec.github_com.spf13.pflag.FlagSet__StringVar
public import Spec.github_com.spf13.pflag.FlagSet__Uint32Var
public import Spec.github_com.spf13.pflag.FlagSet__UintVar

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

theorem etcdmain.newGRPCProxyStartCommand.wp_proof
    (wp_BoolVar : pflag.FlagSet.BoolVar.spec (GF := GF) (hG := hG))
    (wp_DurationVar : pflag.FlagSet.DurationVar.spec (GF := GF) (hG := hG))
    (wp_Flags : cobra.Command.Flags.spec (GF := GF) (hG := hG))
    (wp_IntVar : pflag.FlagSet.IntVar.spec (GF := GF) (hG := hG))
    (wp_StringSliceVar : pflag.FlagSet.StringSliceVar.spec (GF := GF) (hG := hG))
    (wp_StringVar : pflag.FlagSet.StringVar.spec (GF := GF) (hG := hG))
    (wp_Uint32Var : pflag.FlagSet.Uint32Var.spec (GF := GF) (hG := hG))
    (wp_UintVar : pflag.FlagSet.UintVar.spec (GF := GF) (hG := hG)) :
    etcdmain.newGRPCProxyStartCommand.spec (GF := GF) (hG := hG) := by
  wp_start as H
  iunfold etcdmain.proxyVars at H
  icases H with ⟨⟨%v0, G0⟩, ⟨%v1, G1⟩, ⟨%v2, G2⟩, ⟨%v3, G3⟩, ⟨%v4, G4⟩, ⟨%v5, G5⟩, ⟨%v6, G6⟩, ⟨%v7, G7⟩, ⟨%v8, G8⟩, ⟨%v9, G9⟩, ⟨%v10, G10⟩, ⟨%v11, G11⟩, ⟨%v12, G12⟩, ⟨%v13, G13⟩, ⟨%v14, G14⟩, ⟨%v15, G15⟩, ⟨%v16, G16⟩, ⟨%v17, G17⟩, ⟨%v18, G18⟩, ⟨%v19, G19⟩, ⟨%v20, G20⟩, ⟨%v21, G21⟩, ⟨%v22, G22⟩, ⟨%v23, G23⟩, ⟨%v24, G24⟩, ⟨%v25, G25⟩, ⟨%v26, G26⟩, ⟨%v27, G27⟩, G28, ⟨%v29, G29⟩, ⟨%v30, G30⟩, ⟨%v31, G31⟩, ⟨%v32, G32⟩, ⟨%v33, G33⟩, ⟨%v34, G34⟩, ⟨%v35, G35⟩, ⟨%v36, G36⟩, ⟨%v37, G37⟩, ⟨%v38, G38⟩⟩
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
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G3] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f4 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G4] as ⟨Hset, -⟩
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
  wp_apply wp_Flags $$ [$Hcmd] as %f7 ⟨Hset, Hback⟩
  wp_apply wp_DurationVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G7] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f8 ⟨Hset, Hback⟩
  wp_apply wp_DurationVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G8] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f9 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G9] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f10 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G10] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f11 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G11] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f12 ⟨Hset, Hback⟩
  wp_apply wp_IntVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G12] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f13 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G13] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f14 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G14] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f15 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G15] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f16 ⟨Hset, Hback⟩
  wp_apply wp_IntVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G16] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f17 ⟨Hset, Hback⟩
  wp_apply wp_IntVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G17] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f18 ⟨Hset, Hback⟩
  wp_apply wp_DurationVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G18] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f19 ⟨Hset, Hback⟩
  wp_apply wp_DurationVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G19] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f20 ⟨Hset, Hback⟩
  wp_apply wp_DurationVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G20] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f21 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G21] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f22 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G22] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f23 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G23] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f24 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G24] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f25 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G25] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f26 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G26] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f27 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G27] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f28 ⟨Hset, Hback⟩
  wp_apply wp_StringSliceVar _ _ _ _ _ slice.nil _ [] (DFrac.own 1) (by decide) (by unfold csv.fits; decide) $$ [$Hset $G28] as ⟨Hset, -, -⟩
  · iapply ownSlice_nil
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f29 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G29] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f30 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G30] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f31 ⟨Hset, Hback⟩
  wp_apply wp_UintVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G31] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f32 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G32] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f33 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G33] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f34 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G34] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f35 ⟨Hset, Hback⟩
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G35] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f36 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G36] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f37 ⟨Hset, Hback⟩
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by decide) $$ [$Hset $G37] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  wp_apply wp_Flags $$ [$Hcmd] as %f38 ⟨Hset, Hback⟩
  wp_apply wp_Uint32Var _ _ _ _ _ _ _ (by decide) $$ [$Hset $G38] as ⟨Hset, -⟩
  ihave Hcmd := Hback $$ Hset
  iapply HΦ
  iexact Hcmd

end proof

end EtcdGrove
end Perennial
