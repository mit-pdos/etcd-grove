/-
`etcdmain`'s two `init` functions, linked: each proof applied to its callees' proofs, through cobra, pflag and `encoding/csv`'s writer
(no other result of this repository uses those packages' specs, so they have no `Link` of their own).
-/
module

public import Proof.bufio.NewWriter
public import Proof.bufio.NewWriterSize
public import Proof.bufio.NewWriterSizeRep
public import Proof.bufio.Writer__Flush
public import Proof.bufio.Writer__Available
public import Proof.bufio.Writer__WriteByte
public import Proof.bufio.Writer__WriteString
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.unicode.Link
public import Perennial.Proof.unicode.utf8.Link
public import Proof.encoding.csv.NewWriter
public import Proof.encoding.csv.Writer__Flush
public import Proof.encoding.csv.Writer__fieldNeedsQuotes
public import Proof.encoding.csv.Writer__Write
public import Proof.github_com.spf13.pflag.writeAsCSV
public import Proof.github_com.spf13.pflag.NewFlagSet
public import Proof.github_com.spf13.pflag.FlagSet__SetOutput
public import Proof.github_com.spf13.pflag.FlagSet__normalizeFlagName
public import Proof.github_com.spf13.pflag.FlagSet__AddFlag
public import Proof.github_com.spf13.pflag.FlagSet__VarPF
public import Proof.github_com.spf13.pflag.FlagSet__VarP
public import Proof.github_com.spf13.pflag.newStringValue
public import Proof.github_com.spf13.pflag.stringValue__String
public import Proof.github_com.spf13.pflag.FlagSet__StringVar
public import Proof.github_com.spf13.pflag.newBoolValue
public import Proof.github_com.spf13.pflag.boolValue__String
public import Proof.github_com.spf13.pflag.FlagSet__BoolVar
public import Proof.github_com.spf13.pflag.newIntValue
public import Proof.github_com.spf13.pflag.intValue__String
public import Proof.github_com.spf13.pflag.FlagSet__IntVar
public import Proof.github_com.spf13.pflag.newUintValue
public import Proof.github_com.spf13.pflag.uintValue__String
public import Proof.github_com.spf13.pflag.FlagSet__UintVar
public import Proof.github_com.spf13.pflag.newUint32Value
public import Proof.github_com.spf13.pflag.uint32Value__String
public import Proof.github_com.spf13.pflag.FlagSet__Uint32Var
public import Proof.github_com.spf13.pflag.newDurationValue
public import Proof.github_com.spf13.pflag.durationValue__String
public import Proof.github_com.spf13.pflag.FlagSet__DurationVar
public import Proof.github_com.spf13.pflag.newStringSliceValue
public import Proof.github_com.spf13.pflag.stringSliceValue__String
public import Proof.github_com.spf13.pflag.FlagSet__StringSliceVar
public import Proof.github_com.spf13.cobra.Command__Name
public import Proof.github_com.spf13.cobra.Command__DisplayName
public import Proof.github_com.spf13.cobra.Command__CommandPath
public import Proof.github_com.spf13.cobra.Command__Flags
public import Proof.github_com.spf13.cobra.Command__AddCommand
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.newGatewayStartCommand
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.newGatewayCommand
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.newGRPCProxyStartCommand
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.newGRPCProxyCommand
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Init0
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Init1

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
variable [cobra_sem : _root_.Perennial.github_com.spf13.cobra.Assumptions]
variable [pflag_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]
variable [csv_sem : _root_.Perennial.encoding.csv.Assumptions]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

theorem etcdmainLink.csv_NewWriter : csv.NewWriter.spec (GF := GF) (hG := hG) :=
  csv.NewWriter.wp_proof (bufio.NewWriter.wp_proof (bufio.NewWriterSize.wp_proof bufio.NewWriterSize.wp_proofRep))

theorem etcdmainLink.csv_Writer_Flush : csv.Writer.Flush.spec (GF := GF) (hG := hG) :=
  csv.Writer.Flush.wp_proof bufio.Writer.Flush.wp_proof

theorem etcdmainLink.csv_Writer_fieldNeedsQuotes : csv.Writer.fieldNeedsQuotes.spec (GF := GF) (hG := hG) :=
  csv.Writer.fieldNeedsQuotes.wp_proof _root_.Perennial.unicode.utf8.wp_DecodeRuneInString _root_.Perennial.unicode.wp_IsSpace

theorem etcdmainLink.csv_Writer_Write : csv.Writer.Write.spec (GF := GF) (hG := hG) :=
  csv.Writer.Write.wp_proof _root_.Perennial.unicode.utf8.wp_ValidRune etcdmainLink.csv_Writer_fieldNeedsQuotes (bufio.Writer.WriteString.wp_proof bufio.Writer.Available.wp_proof) (bufio.Writer.WriteByte.wp_proof bufio.Writer.Flush.wp_proof) _root_.Perennial.strings.wp_IndexAny

theorem etcdmainLink.pflag_writeAsCSV : pflag.writeAsCSV.spec (GF := GF) (hG := hG) :=
  pflag.writeAsCSV.wp_proof etcdmainLink.csv_NewWriter etcdmainLink.csv_Writer_Write etcdmainLink.csv_Writer_Flush _root_.Perennial.bytes.Buffer.wp_Write _root_.Perennial.bytes.Buffer.wp_String _root_.Perennial.strings.wp_TrimSuffix

theorem etcdmainLink.pflag_NewFlagSet : pflag.NewFlagSet.spec (GF := GF) (hG := hG) :=
  pflag.NewFlagSet.wp_proof

theorem etcdmainLink.pflag_FlagSet_SetOutput : pflag.FlagSet.SetOutput.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.SetOutput.wp_proof

theorem etcdmainLink.pflag_FlagSet_normalizeFlagName : pflag.FlagSet.normalizeFlagName.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.normalizeFlagName.wp_proof

theorem etcdmainLink.pflag_FlagSet_AddFlag : pflag.FlagSet.AddFlag.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.AddFlag.wp_proof etcdmainLink.pflag_FlagSet_normalizeFlagName

theorem etcdmainLink.pflag_FlagSet_VarPF : pflag.FlagSet.VarPF.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.VarPF.wp_proof etcdmainLink.pflag_FlagSet_AddFlag

theorem etcdmainLink.pflag_FlagSet_VarP : pflag.FlagSet.VarP.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.VarP.wp_proof etcdmainLink.pflag_FlagSet_VarPF

theorem etcdmainLink.pflag_newStringValue : pflag.newStringValue.spec (GF := GF) (hG := hG) :=
  pflag.newStringValue.wp_proof

theorem etcdmainLink.pflag_stringValue_String : pflag.stringValue.String.spec (GF := GF) (hG := hG) :=
  pflag.stringValue.String.wp_proof

theorem etcdmainLink.pflag_FlagSet_StringVar : pflag.FlagSet.StringVar.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.StringVar.wp_proof etcdmainLink.pflag_newStringValue etcdmainLink.pflag_stringValue_String etcdmainLink.pflag_FlagSet_VarP

theorem etcdmainLink.pflag_newBoolValue : pflag.newBoolValue.spec (GF := GF) (hG := hG) :=
  pflag.newBoolValue.wp_proof

theorem etcdmainLink.pflag_boolValue_String : pflag.boolValue.String.spec (GF := GF) (hG := hG) :=
  pflag.boolValue.String.wp_proof

theorem etcdmainLink.pflag_FlagSet_BoolVar : pflag.FlagSet.BoolVar.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.BoolVar.wp_proof etcdmainLink.pflag_newBoolValue etcdmainLink.pflag_boolValue_String etcdmainLink.pflag_FlagSet_VarPF

theorem etcdmainLink.pflag_newIntValue : pflag.newIntValue.spec (GF := GF) (hG := hG) :=
  pflag.newIntValue.wp_proof

theorem etcdmainLink.pflag_intValue_String : pflag.intValue.String.spec (GF := GF) (hG := hG) :=
  pflag.intValue.String.wp_proof

theorem etcdmainLink.pflag_FlagSet_IntVar : pflag.FlagSet.IntVar.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.IntVar.wp_proof etcdmainLink.pflag_newIntValue etcdmainLink.pflag_intValue_String etcdmainLink.pflag_FlagSet_VarP

theorem etcdmainLink.pflag_newUintValue : pflag.newUintValue.spec (GF := GF) (hG := hG) :=
  pflag.newUintValue.wp_proof

theorem etcdmainLink.pflag_uintValue_String : pflag.uintValue.String.spec (GF := GF) (hG := hG) :=
  pflag.uintValue.String.wp_proof

theorem etcdmainLink.pflag_FlagSet_UintVar : pflag.FlagSet.UintVar.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.UintVar.wp_proof etcdmainLink.pflag_newUintValue etcdmainLink.pflag_uintValue_String etcdmainLink.pflag_FlagSet_VarP

theorem etcdmainLink.pflag_newUint32Value : pflag.newUint32Value.spec (GF := GF) (hG := hG) :=
  pflag.newUint32Value.wp_proof

theorem etcdmainLink.pflag_uint32Value_String : pflag.uint32Value.String.spec (GF := GF) (hG := hG) :=
  pflag.uint32Value.String.wp_proof

theorem etcdmainLink.pflag_FlagSet_Uint32Var : pflag.FlagSet.Uint32Var.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.Uint32Var.wp_proof etcdmainLink.pflag_newUint32Value etcdmainLink.pflag_uint32Value_String etcdmainLink.pflag_FlagSet_VarP

theorem etcdmainLink.pflag_newDurationValue : pflag.newDurationValue.spec (GF := GF) (hG := hG) :=
  pflag.newDurationValue.wp_proof

theorem etcdmainLink.pflag_durationValue_String : pflag.durationValue.String.spec (GF := GF) (hG := hG) :=
  pflag.durationValue.String.wp_proof

theorem etcdmainLink.pflag_FlagSet_DurationVar : pflag.FlagSet.DurationVar.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.DurationVar.wp_proof etcdmainLink.pflag_newDurationValue etcdmainLink.pflag_durationValue_String etcdmainLink.pflag_FlagSet_VarP

theorem etcdmainLink.pflag_newStringSliceValue : pflag.newStringSliceValue.spec (GF := GF) (hG := hG) :=
  pflag.newStringSliceValue.wp_proof

theorem etcdmainLink.pflag_stringSliceValue_String : pflag.stringSliceValue.String.spec (GF := GF) (hG := hG) :=
  pflag.stringSliceValue.String.wp_proof etcdmainLink.pflag_writeAsCSV

theorem etcdmainLink.pflag_FlagSet_StringSliceVar : pflag.FlagSet.StringSliceVar.spec (GF := GF) (hG := hG) :=
  pflag.FlagSet.StringSliceVar.wp_proof etcdmainLink.pflag_newStringSliceValue etcdmainLink.pflag_stringSliceValue_String etcdmainLink.pflag_FlagSet_VarP

theorem etcdmainLink.cobra_Command_Name : cobra.Command.Name.spec (GF := GF) (hG := hG) :=
  cobra.Command.Name.wp_proof

theorem etcdmainLink.cobra_Command_DisplayName : cobra.Command.DisplayName.spec (GF := GF) (hG := hG) :=
  cobra.Command.DisplayName.wp_proof etcdmainLink.cobra_Command_Name

theorem etcdmainLink.cobra_Command_CommandPath : cobra.Command.CommandPath.spec (GF := GF) (hG := hG) :=
  cobra.Command.CommandPath.wp_proof etcdmainLink.cobra_Command_DisplayName etcdmainLink.cobra_Command_Name

theorem etcdmainLink.cobra_Command_Flags : cobra.Command.Flags.spec (GF := GF) (hG := hG) :=
  cobra.Command.Flags.wp_proof etcdmainLink.cobra_Command_DisplayName etcdmainLink.pflag_NewFlagSet etcdmainLink.pflag_FlagSet_SetOutput

theorem etcdmainLink.cobra_Command_AddCommand : cobra.Command.AddCommand.spec (GF := GF) (hG := hG) :=
  cobra.Command.AddCommand.wp_proof etcdmainLink.cobra_Command_CommandPath etcdmainLink.cobra_Command_Name

theorem etcdmain.wp_newGatewayStartCommand : etcdmain.newGatewayStartCommand.spec (GF := GF) (hG := hG) :=
  etcdmain.newGatewayStartCommand.wp_proof etcdmainLink.pflag_FlagSet_BoolVar etcdmainLink.pflag_FlagSet_DurationVar etcdmainLink.cobra_Command_Flags etcdmainLink.pflag_FlagSet_StringSliceVar etcdmainLink.pflag_FlagSet_StringVar

theorem etcdmain.wp_newGatewayCommand : etcdmain.newGatewayCommand.spec (GF := GF) (hG := hG) :=
  etcdmain.newGatewayCommand.wp_proof etcdmainLink.cobra_Command_AddCommand etcdmain.wp_newGatewayStartCommand

theorem etcdmain.wp_newGRPCProxyStartCommand : etcdmain.newGRPCProxyStartCommand.spec (GF := GF) (hG := hG) :=
  etcdmain.newGRPCProxyStartCommand.wp_proof etcdmainLink.pflag_FlagSet_BoolVar etcdmainLink.pflag_FlagSet_DurationVar etcdmainLink.cobra_Command_Flags etcdmainLink.pflag_FlagSet_IntVar etcdmainLink.pflag_FlagSet_StringSliceVar etcdmainLink.pflag_FlagSet_StringVar etcdmainLink.pflag_FlagSet_Uint32Var etcdmainLink.pflag_FlagSet_UintVar

theorem etcdmain.wp_newGRPCProxyCommand : etcdmain.newGRPCProxyCommand.spec (GF := GF) (hG := hG) :=
  etcdmain.newGRPCProxyCommand.wp_proof etcdmainLink.cobra_Command_AddCommand etcdmain.wp_newGRPCProxyStartCommand

theorem etcdmain.wp_init_0 : etcdmain.init_0.spec (GF := GF) (hG := hG) :=
  etcdmain.init_0.wp_proof etcdmainLink.cobra_Command_AddCommand etcdmain.wp_newGatewayCommand

theorem etcdmain.wp_init_1 : etcdmain.init_1.spec (GF := GF) (hG := hG) :=
  etcdmain.init_1.wp_proof etcdmainLink.cobra_Command_AddCommand etcdmain.wp_newGRPCProxyCommand

end linked

end EtcdGrove
end Perennial
