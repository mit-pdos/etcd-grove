/-
**`encoding/gob`'s names-only functions and methods over `opaque` bodies** (etcd-grove#94 N10,
2026-12-15; coordinator-E's batch plan 7742304004 and option (a) 7742572960). Each function SwiftPaxos's
proof calls but goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose
`trusted` (`Code/encoding/gob.toml`): its body is an `opaque X.impl` (`TrustedCode/encoding/gob.lean`),
the same in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`,
`MethodUnfold (ptr Encoder)`/`(ptr Decoder)`). `X.implSpec impl` is `X.spec` with the body `impl` in
place of the entry, the axiom `X.implOk` is `X.implSpec X.impl` over the fixed vocabulary
(`swiftLibsOf π`, as the old axiom), and `X.wp_proof` (the files `<X>.lean`) is a theorem from it. Each
axiom's argument is its file's header (and `notes/axiom-review/dsv-fix4/encoding-gob.md`). Witnesses:
`ImplOkWitness.lean` (`Decoder.Decode`); the others need a shared model of gob's vocabulary
(`notes/axiom-review/pinN10-unreached.md`).
-/
module

public import SwiftPaxos.Proof.encoding.gob.Vocab
public import SwiftPaxos.Spec.encoding.gob.NewEncoder
public import SwiftPaxos.Spec.encoding.gob.NewDecoder
public import SwiftPaxos.Spec.encoding.gob.Encoder__EncodeW
public import SwiftPaxos.Spec.encoding.gob.Decoder__Decode

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.encoding.gob

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section stmts
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [github_com.imdea_software.swiftpaxos.SwiftNetPkgState GF]

/-- `NewEncoder.spec` of the body `impl` in place of the table entry (etcd-grove#94 N10). -/
abbrev NewEncoder.implSpec (impl : val) : Prop :=
  ∀ (w : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.gob }}
    (App (Val impl) (Val #w))
  {{ (enc : Loc), RET #enc; encoding.gob.ownEncoder enc w }}

/-- `NewDecoder.spec` of the body `impl` in place of the table entry (etcd-grove#94 N10). -/
abbrev NewDecoder.implSpec (impl : val) : Prop :=
  ∀ (br : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.gob }}
    (App (Val impl)
      (Val #(interface.mkOk (go.GoType.PointerType bufio.Reader.ty) #br)))
  {{ (dec : Loc), RET #dec;
      encoding.gob.ownDecoder dec (interface.mkOk (go.GoType.PointerType bufio.Reader.ty) #br) }}

/-- `Encoder.EncodeW.spec` of the body `impl` in place of the table entry (etcd-grove#94 N10). -/
abbrev Encoder.EncodeW.implSpec (impl : val) : Prop :=
  ∀ (enc : Loc) (e : GoInterfaceOk) (S Q : List w8 → IProp GF) (W : List w8) (l : Loc)
    (dq : DFrac) (m : github_com.imdea_software.swiftpaxos.sp.SyncWire),
  (∀ m', github_com.imdea_software.swiftpaxos.sp.KitVal.equiv (.msync m) (.msync m') →
    encoding.gob.gobFits (GF := GF) m') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.gob ∗
      writeSink e S Q ∗ bufio.prefixClosed Q ∗
      encoding.gob.ownEncoder enc (interface.ok e) ∗ S W ∗ syncOwn l dq m ∗
      □ (∀ (m' : github_com.imdea_software.swiftpaxos.sp.SyncWire) (bs : List w8),
        ⌜github_com.imdea_software.swiftpaxos.sp.KitVal.equiv (.msync m) (.msync m') ∧
          encoding.gob.gobBytes (GF := GF) m' bs⌝ -∗ □ Q (W ++ bs)) }}
    (App (App (Val impl) (Val #enc))
      (Val #(interface.mkOk (go.GoType.PointerType github_com.imdea_software.swiftpaxos.swift.MSync.ty) #l)))
  {{ (err : GoInterface), RET #err;
      ∃ (m' : github_com.imdea_software.swiftpaxos.sp.SyncWire) (bs : List w8),
      ⌜github_com.imdea_software.swiftpaxos.sp.KitVal.equiv (.msync m) (.msync m') ∧
        encoding.gob.gobBytes (GF := GF) m' bs⌝ ∗
      syncOwn l dq m ∗ S (W ++ bs) }}

/-- `Decoder.Decode.spec` of the body `impl` in place of the table entry (etcd-grove#94 N10). -/
abbrev Decoder.Decode.implSpec (impl : val) : Prop :=
  ∀ (dec : Loc) (rd : GoInterface) (I : List w8 → IProp GF) (R : List w8) (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.gob ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      bufio.readsOk rd I ∗ I R ∗ encoding.gob.ownDecoder dec rd ∗
      l ↦ (Perennial.zero_val github_com.imdea_software.swiftpaxos.swift.MSync) }}
    (App (App (Val impl) (Val #dec))
      (Val #(interface.mkOk (go.GoType.PointerType github_com.imdea_software.swiftpaxos.swift.MSync.ty) #l)))
  {{ (e : GoInterface), RET #e; ∃ data : List w8, I (R ++ data) ∗
      ((⌜e = interface.nil⌝ ∗ ∃ m' : github_com.imdea_software.swiftpaxos.sp.SyncWire,
          ⌜∀ (m : github_com.imdea_software.swiftpaxos.sp.SyncWire) (bs u w : List w8),
            encoding.gob.gobBytes (GF := GF) m bs → data ++ u = bs ++ w →
            data = bs ∧ github_com.imdea_software.swiftpaxos.sp.KitVal.equiv (.msync m) (.msync m')⌝ ∗
          syncOwn l (DFrac.own 1) m') ∨
        ⌜e ≠ interface.nil⌝) }}

end stmts

section axioms
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [github_com.imdea_software.swiftpaxos.examples.swiftnet.Assumptions]

/-- **Trust-boundary axiom** of `NewEncoder` (until etcd-grove#94 N10 the axiom
`encoding.gob.NewEncoder.wp_proof`, over the table entry): `NewEncoder.lean`'s header. -/
axiom NewEncoder.implOk [_root_.Perennial.encoding.gob.Assumptions] (π : Net.NetProtoGS) :
  letI := encoding.gob.swiftLibsOf (GF := GF) π
  NewEncoder.implSpec (GF := GF) NewEncoder.impl

/-- **Trust-boundary axiom** of `NewDecoder` (until etcd-grove#94 N10 the axiom
`encoding.gob.NewDecoder.wp_proof`, over the table entry): `NewDecoder.lean`'s header. -/
axiom NewDecoder.implOk [_root_.Perennial.encoding.gob.Assumptions] (π : Net.NetProtoGS) :
  letI := encoding.gob.swiftLibsOf (GF := GF) π
  NewDecoder.implSpec (GF := GF) NewDecoder.impl

/-- **Trust-boundary axiom** of `(*Encoder).Encode` (until etcd-grove#94 N10 the axiom
`encoding.gob.Encoder.EncodeW.wp_proof`, over the table entry): `Encoder__EncodeW.lean`'s header. -/
axiom Encoder.EncodeW.implOk [_root_.Perennial.encoding.gob.Assumptions] (π : Net.NetProtoGS) :
  letI := encoding.gob.swiftLibsOf (GF := GF) π
  Encoder.EncodeW.implSpec (GF := GF) Encoder.Encode.impl

include sem in
/-- **Trust-boundary axiom** of `(*Decoder).Decode` (until etcd-grove#94 N10 the axiom
`encoding.gob.Decoder.Decode.wp_proof`, over the table entry): `Decoder__Decode.lean`'s header. -/
axiom Decoder.Decode.implOk [_root_.Perennial.encoding.gob.Assumptions] (π : Net.NetProtoGS) :
  letI := encoding.gob.swiftLibsOf (GF := GF) π
  Decoder.Decode.implSpec (GF := GF) Decoder.Decode.impl

end axioms

end Perennial.encoding.gob
