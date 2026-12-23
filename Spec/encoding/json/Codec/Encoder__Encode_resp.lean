/-
`enc.Encode(v)` over the encoding/json model's registered codec, on an encoder writing to an HTTP
handler's `http.ResponseWriter` (#85, 2026-12-04: etcd's peer members handler,
`json.NewEncoder(w).Encode(cluster.Members())`). The sibling of `Encoder__Encode_conn.lean`, over the
response writer's contract (`http.respWrite_spec`) in place of a connection's: the model's `Encode`
writes the encoding and a newline in one `Write` (Go's), which needs the protocol of the response with
them appended, and a `Write` error is net/http's (`http.errStrOk`). Proved at the model's encoder,
`Proof/encoding/json/Codec/Encoder__Encode_resp.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.Registry
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std EtcdGrove

namespace encoding.json

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [encoding.json.Assumptions] [EncoderRep GF]

/-- Preserve the precise header resource on a marshal error. A handler returning without
writing can then give back the original empty map for server completion. -/
abbrev Encoder.Encode_resp.specReady : Prop :=
  ∀ (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64) (enc : Loc) (v : GoInterface)
    (H : http.HttpNet GF) (wi : GoInterfaceOk) (a : GoString) (R : http.HReq) (γk : GName)
    (st : Option w64) (W : List w8) (Ψ : Option (List w8) → IProp GF)
    (Ready : IProp GF),
  (Ready ⊢ http.hdrsReady H (GoInterface.ok wi) a R st) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ marshalVia J F v ∗
      EncoderRep.encOk (GF := GF) enc (GoInterface.ok wi) ∗
      http.respWriter H (GoInterface.ok wi) a R γk st W ∗ Ready ∗
      J.enc v Ψ ∗
      (∀ bs, Ψ (some bs) -∗
        □ (H.proto a).resp R γk (st.getD (W64 200)) (W ++ (bs ++ [W8 10])) ∗ Ψ (some bs)) }}
    (App (Val (enc @!! go.GoType.PointerType encoding.json.Encoder.ty @!! go!"Encode")) (Val #v))
  {{ (err : GoInterface), RET #err;
      (⌜err ≠ interface.nil⌝ ∗ http.respWriter H (GoInterface.ok wi) a R γk st W ∗
        Ready ∗ Ψ none) ∨
      (∃ (bs : List w8) (k : Nat),
        ⌜k ≤ bs.length + 1 ∧ (err = interface.nil → k = bs.length + 1)⌝ ∗
        http.respWriter H (GoInterface.ok wi) a R γk (some (st.getD (W64 200))) (W ++ (bs ++ [W8 10]).take k) ∗
        Ψ (some bs) ∗ http.errStrOk err) }}

/-- `enc.Encode(v)`, `enc` a healthy encoder writing to the handler's response writer `wr` (of request `R`
to `a` over the network `H`, status `st`, `W` written, its headers ready), `v` marshalled by its own method or
the registered codec (`marshalVia J F v`), meeting `J`, the encoding allowed as the response's next bytes after
`W` (at the status the write commits, `st` or `200`): `Marshal` failed (`err` non-nil, `Ψ none`, nothing
written, the writer as it was); or the encoding `bs` and a newline were written in one `Write`, `k` bytes of
them (all of them when `err` is nil), the status committed, `err` net/http's or nil. -/
abbrev Encoder.Encode_resp.spec : Prop :=
  ∀ (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64) (enc : Loc) (v : GoInterface)
    (H : http.HttpNet GF) (wi : GoInterfaceOk) (a : GoString) (R : http.HReq) (γk : GName)
    (st : Option w64) (W : List w8) (Ψ : Option (List w8) → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ marshalVia J F v ∗
      EncoderRep.encOk (GF := GF) enc (GoInterface.ok wi) ∗
      http.respWriter H (GoInterface.ok wi) a R γk st W ∗ http.hdrsReady H (GoInterface.ok wi) a R st ∗
      J.enc v Ψ ∗
      (∀ bs, Ψ (some bs) -∗
        □ (H.proto a).resp R γk (st.getD (W64 200)) (W ++ (bs ++ [W8 10])) ∗ Ψ (some bs)) }}
    (App (Val (enc @!! go.GoType.PointerType encoding.json.Encoder.ty @!! go!"Encode")) (Val #v))
  {{ (err : GoInterface), RET #err;
      (⌜err ≠ interface.nil⌝ ∗ http.respWriter H (GoInterface.ok wi) a R γk st W ∗
        http.hdrsReady H (GoInterface.ok wi) a R st ∗ Ψ none) ∨
      (∃ (bs : List w8) (k : Nat),
        ⌜k ≤ bs.length + 1 ∧ (err = interface.nil → k = bs.length + 1)⌝ ∗
        http.respWriter H (GoInterface.ok wi) a R γk (some (st.getD (W64 200))) (W ++ (bs ++ [W8 10]).take k) ∗
        Ψ (some bs) ∗ http.errStrOk err) }}

end spec

end encoding.json
end Perennial
