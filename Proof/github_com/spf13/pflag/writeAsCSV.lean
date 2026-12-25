/-
`pflag.writeAsCSV` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.writeAsCSV
public import Spec.encoding.csv.NewWriter
public import Spec.encoding.csv.Writer__Write
public import Spec.encoding.csv.Writer__Flush
public import Proof.bytes.BufferStream
public import Proof.bytes.Buffer
public import Perennial.Spec.bytes.Buffer__String
public import Perennial.Spec.strings.TrimSuffix

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

theorem pflag.writeAsCSV.wp_proof
    (wp_NewWriter : csv.NewWriter.spec (GF := GF) (hG := hG))
    (wp_Write : csv.Writer.Write.spec (GF := GF) (hG := hG))
    (wp_Flush : csv.Writer.Flush.spec (GF := GF) (hG := hG))
    (wp_BufWrite : _root_.Perennial.bytes.Buffer.Write.spec (GF := GF) (hG := hG))
    (wp_BufString : _root_.Perennial.bytes.Buffer.String.spec (GF := GF) (hG := hG))
    (wp_TrimSuffix : _root_.Perennial.strings.TrimSuffix.spec (GF := GF) (hG := hG)) :
    pflag.writeAsCSV.spec (GF := GF) (hG := hG) := by
  intro sl vs dq hv
  wp_start as Hs
  try wp_auto
  ihave Hbuf := bufferM.ownBuffer_new _ $$ «$r0»
  rw [bufferM.ownBuffer_eq]
  ihave #Hw := bytes.Buffer.streamWriterOk wp_BufWrite «$r0_ptr»
  wp_apply wp_NewWriter ⟨go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty, #«$r0_ptr»⟩ (_root_.Perennial.bytes.ownBuffer «$r0_ptr») (fun _ => iprop(False)) []
    (by simp only [ne_eq, go.GoType.PointerType.injEq]; unfold _root_.Perennial.bytes.Buffer.ty _root_.Perennial.bufio.Writer.ty; simp) $$ [$Hbuf] as %w H
  · iexact Hw
  try wp_auto
  wp_apply wp_Write w _ _ _ [] sl dq vs hv $$ [$H $Hs] as %text ⟨H, Hs⟩
  try wp_auto
  wp_apply wp_Flush $$ H as %k %e ⟨-, H⟩
  ihave Hbuf := csv.ownWriter_sent _ _ _ _ _ _ _ $$ H
  wp_apply wp_BufString $$ Hbuf as Hbuf
  wp_apply wp_TrimSuffix
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
