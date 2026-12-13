/- Lean-first (no Rocq counterpart).

The proof of `localVnode.genId.spec`
(`Chord/Spec/github_com/armon/go_chord/localVnode__genId.lean`): `HashFunc` is `sha1.New`
(`cfgOk`); the digest absorbs the host name, then `binary.Write` of `idx` (its two big-endian
bytes, `be16`), and `Sum(nil)` is `chordId`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__genId
public import Chord.Spec.crypto.sha1.New
public import Chord.Spec.crypto.sha1.digest__Sum
public import Chord.Spec.encoding.binary.Write
public import Perennial.Spec.crypto.sha1.digest__Write

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

/-- `chordId`'s two index bytes are `idx`'s big-endian encoding (`binary.Write(hash,
binary.BigEndian, idx)` of a `uint16`). -/
theorem chordId_eq_sha1_be16 (host : GoString) (idx : w16) :
    chordId host (uint.nat idx) = crypto.sha1.sha1 (host ++ encoding.binary.be16 idx) := by
  have hlt := idx.isLt
  simp only [chordId, encoding.binary.be16]
  congr 2
  simp only [List.cons.injEq, and_true]
  constructor <;> (apply BitVec.eq_of_toNat_eq; simp [W8, uint.Z, uint.nat, Nat.shiftRight_eq_div_pow]; try omega)

/-- See the file header. -/
theorem localVnode.genId.wp_proof
    (wp_New : crypto.sha1.New.spec (GF := GF) (hG := hG))
    (wp_Write : crypto.sha1.digest.Write.spec (GF := GF) (hG := hG))
    (wp_binWrite : encoding.binary.Write.spec (GF := GF) (hG := hG))
    (wp_Sum : crypto.sha1.digest.Sum.spec (GF := GF) (hG := hG)) :
    localVnode.genId.spec (GF := GF) (hG := hG) := by
  intro lv r cfg cv idx s0 Hoff Hcok
  obtain ⟨_, _, Hhf, _⟩ := Hcok
  wp_start as ⟨#Hring, #Hcfg, #Hcv, Hid⟩
  iStructNamed Hcv
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hbinit := encoding.binary.isInit_access $$ Hbin
  icases Hbinit with ⟨-, #Hbe, -⟩
  wp_auto
  rw [Hhf]
  wp_apply wp_New as %d ⟨%v, Hd, %Hv⟩
  wp_apply (wp_string_to_bytes cv.Hostname') as %hs ⟨Hhs, -⟩
  wp_apply (wp_Write d v [] hs (DFrac.own 1) cv.Hostname' Hoff Hv) $$ [Hd Hhs] as ⟨%v1, Hd, %Hv1, -⟩
  · iframe
  wp_apply (wp_binWrite d v1 ([] ++ cv.Hostname') _ idx Hoff Hv1) $$ [Hd] as ⟨%v2, Hd, %Hv2⟩
  · iframe
  wp_apply (wp_Sum d v2 ([] ++ cv.Hostname' ++ encoding.binary.be16 idx) slice.nil [] Hoff Hv2) $$ [Hd] as %kh ⟨Hd, Hkh, -⟩
  · iframe Hd
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  iapply HΦ
  iexists kh
  iframe Hid
  rw [chordId_eq_sha1_be16]
  simp only [List.nil_append]
  iexact Hkh

end proof

end github_com.armon.go_chord

end Perennial
