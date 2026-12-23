/- Lean-first (no Rocq counterpart).

`chordnet`'s linked results: `Node.spec`, from its proof over go-chord's linked results, chordnet's
own functions' proofs, and the library specs (Perennial's, and `crypto/sha1`'s `New` and
`(*digest).Sum`, proved here: `Chord/Proof/crypto/sha1/`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.Node
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.WellFormed
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.Config
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.VnodeId
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.equalBytes
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.IsVnode
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.LookupOk
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.Before
public import Perennial.Proof.bytes.Link
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.digit
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.digits
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.ms
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.join
public import Chord.Proof.crypto.sha1.New
public import Chord.Proof.crypto.sha1.digest__Sum
public import Chord.Proof.github_com.armon.go_chord.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Link
public import Perennial.Proof.crypto.sha1.Link
public import Perennial.Proof.crypto.internal.boring.Link
public import Perennial.Proof.math.rand.Link
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace EtcdGrove.chordnet

open github_com.armon.go_chord github_com.armon.go_chord.examples.chordnet

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem wp_sha1_New : crypto.sha1.New.spec (GF := GF) (hG := hG) :=
  crypto.sha1.New.wp_proof crypto.sha1.digest.wp_Reset

theorem wp_sha1_digest_Sum : crypto.sha1.digest.Sum.spec (GF := GF) (hG := hG) :=
  crypto.sha1.digest.Sum.wp_proof crypto.internal.boring.wp_Unreachable
    crypto.sha1.digest.wp_checkSum

theorem wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG) :=
  WellFormed.wp_proof EtcdGrove.scw.wp_AddrOk

theorem wp_Config : Config.spec (GF := GF) (hG := hG) :=
  Config.wp_proof EtcdGrove.chord.wp_DefaultConfig

theorem wp_VnodeId : VnodeId.spec (GF := GF) (hG := hG) :=
  VnodeId.wp_proof wp_sha1_New crypto.sha1.digest.wp_Write wp_sha1_digest_Sum

theorem wp_equalBytes : equalBytes.spec (GF := GF) (hG := hG) :=
  equalBytes.wp_proof

theorem wp_IsVnode : IsVnode.spec (GF := GF) (hG := hG) :=
  IsVnode.wp_proof wp_VnodeId wp_equalBytes

theorem wp_Before : Before.spec (GF := GF) (hG := hG) :=
  Before.wp_proof _root_.Perennial.bytes.wp_Equal _root_.Perennial.bytes.wp_Compare

theorem wp_LookupOk : LookupOk.spec (GF := GF) (hG := hG) :=
  LookupOk.wp_proof wp_IsVnode wp_Before _root_.Perennial.crypto.sha1.wp_Sum

theorem wp_digit : digit.spec (GF := GF) (hG := hG) :=
  digit.wp_proof

theorem wp_digits : digits.spec (GF := GF) (hG := hG) :=
  digits.wp_proof wp_digit

theorem wp_ms : ms.spec (GF := GF) (hG := hG) :=
  ms.wp_proof math.rand.wp_Intn

theorem wp_join [HasExt reflectExt] : join.spec (GF := GF) (hG := hG) :=
  join.wp_proof wp_Config wp_ms EtcdGrove.chord.wp_Create EtcdGrove.chord.wp_Join math.rand.wp_Intn
    time.wp_Sleep

theorem wp_Node [HasExt reflectExt] : Node.spec (GF := GF) (hG := hG) :=
  Node.wp_proof EtcdGrove.chord.wp_InitTCPTransport EtcdGrove.chord.wp_Ring_Lookup
    EtcdGrove.chord.wp_Ring_Leave wp_WellFormed wp_join wp_ms wp_digits wp_LookupOk math.rand.wp_Intn
    time.wp_Sleep

end link

end EtcdGrove.chordnet

end Perennial
