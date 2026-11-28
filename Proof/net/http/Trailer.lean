/-
**HTTP trailers** (pr-nocrash/etcd-22953, 2026-11-28): what rafthttp's snapshot digest
(etcd-io/etcd#22953, `snapshot_digest.go`) needs of net/http's `Request.Trailer`, on both sides, and
the reader contracts the digest reader is proved over. Lean-first.

Go's contract (go1.27.3 `net/http/request.go`, `Request.Trailer`): "For server requests, the Trailer
map initially contains only the trailer keys, with nil values. ... While the handler is reading from
Body, it must not reference Trailer. After reading from Body returns EOF, Trailer can be read again";
"For client requests, Trailer must be initialized to a map containing the trailer keys to later send.
The values may be nil or their final values. ... After the HTTP request is sent the map values can be
updated while the request body is read. Once the body returns EOF, the caller must not mutate
Trailer."

* **Server side** (`bodyStream_trailer`, an axiom): the request's `Trailer` field and its map belong
  to the request body's reader (`bodyStream`): Go's HTTP/1 body reader writes them when it reads the
  chunked body's trailer section (`body.readTrailer`'s `mergeSetHeader(&rr.Trailer, ...)`,
  `transfer.go`), inside a `Read` of the body, in the handler's goroutine; between two `Read`s the
  handler may use them. (The model's server is plain HTTP/1.1, `http.Serve` on a `net` listener: no
  HTTP/2, whose server writes a request's trailers from the connection's goroutine.)
* **Client side**: a request's trailer map `tm` is the transport's once the request is sent, and its
  body's `Read`s may update it: the body is a stream whose every `Read` is handed the map's ownership
  and gives it back (`streamHasF rd (trMap tm)`, `streamHasTr`), what `NewRequestTr_ok` takes; it
  returns `trInReq r tm`, the right to set `r.Trailer` to `tm`, and only to `tm` (or `nil`):
  `reqRest_trailer` lends the field, out of the request being built, back for those values only.
  Go's transport reads the map's keys before the body's first `Read` and its values after the body's
  `EOF` (`transferWriter`, `transfer.go`), in the goroutine that calls the body's `Read`s: the map's
  ownership is then the stream's, never another goroutine's.
-/
module

public import Proof.net.http.Proved
public import Proof.net.http.Axioms

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A trailer map at `tm`** (exclusive): `nil`, or a header map holding some headers. -/
def trMap (tm : Loc) : IProp GF :=
  iprop(⌜tm = null⌝ ∨ ∃ hs : List (GoString × GoString), hdrOwn tm hs)

/-- **The right to read the stream of `rd`, in `Pre` and `Φ`, each `Read` handed `F`** (exclusive):
`streamHas` with the resource `F` beside the reader's state, given to each `Read` and given back. -/
def streamHasF (rd : GoInterface) (F : IProp GF) (Pre Φ : List w8 → Prop) : IProp GF :=
  iprop(∃ (Src : List w8 → IProp GF) (e : GoInterface), ioEOF e ∗
    streamReaderOk rd (fun r => iprop(Src r ∗ F)) Pre Φ e ∗ Src [] ∗ F ∗ ⌜prefixClosed Pre⌝)

/-- **A streamed request body whose `Read`s may update the trailer map `tm`**. -/
abbrev streamHasTr (rd : GoInterface) (tm : Loc) (Pre Φ : List w8 → Prop) : IProp GF :=
  streamHasF rd (trMap tm) Pre Φ

theorem streamHasF_streamHas (rd : GoInterface) (F : IProp GF) (Pre Φ : List w8 → Prop) :
    streamHasF (GF := GF) rd F Pre Φ ⊢ streamHas rd Pre Φ := by
  unfold streamHasF streamHas
  iintro ⟨%Src, %e, #He, #Hr, HS, HF, %Hpc⟩
  iexists (fun r => iprop(Src r ∗ F)), e
  dsimp only
  iframe #; iframe HS HF
  ipureintro; exact Hpc

/-- **A reader of the stream in `Pre` and `Φ`, from the state `Src`, of non-negative counts and
well-typed errors** (persistent): `streamReaderOk` with `n` the count delivered and the error
`io.ptrTyped` (what comparing it with `io.EOF` needs), the bytes past those delivered unchanged; a
request body's reader is one (`bodyStream_strong`). -/
def strongReaderOk (rd : GoInterface) (Src : List w8 → IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) : IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜rd = GoInterface.ok ri⌝ ∗
    □ (∀ (r : List w8) (p : GoSlice) (xs : List w8),
      {{ Src r ∗ p ↦* xs ∗ ioEOF e }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ Pre (r ++ ys) ∧ (err = e → Φ (r ++ ys)) ∧
            _root_.Perennial.io.ptrTyped err⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ Src (r ++ ys) }}))

instance strongReaderOk_persistent (rd : GoInterface) (Src : List w8 → IProp GF)
    (Pre Φ : List w8 → Prop) (e : GoInterface) : Persistent (strongReaderOk rd Src Pre Φ e) := by
  unfold strongReaderOk; infer_instance

/-- A request body's reader is a `strongReaderOk` of its stream. -/
theorem bodyStream_strong (hR : bodyStreamRead_spec (GF := GF)) (rd : GoInterface)
    (Pre Φ : List w8 → Prop) (e : GoInterface) (hrd : rd ≠ GoInterface.nil) :
    ⊢ strongReaderOk (GF := GF) rd (bodyStream rd Pre Φ) Pre Φ e := by
  cases rd with
  | nil => exact absurd rfl hrd
  | ok ri =>
    unfold strongReaderOk
    iexists ri
    isplitr
    · ipureintro; rfl
    iintro !> %r %p %xs %Ψ !> ⟨Hs, Hp, #He⟩ HΨ
    iapply (hR _ ri Pre Φ r p xs e rfl) $$ [$Hs $Hp $He]
    iintro !> %n %err ⟨%ys, %Hy, Hp, Hs, -, %Hpt⟩
    iapply HΨ
    iexists ys
    iframe
    ipureintro
    exact ⟨Hy.1, Hy.2.1, Hy.2.2, Hpt⟩

/-- **The right to set the request `r`'s `Trailer` to `tm`** (exclusive, opaque; `NewRequestTr_ok`
gives it for a body whose stream holds `tm`, `reqRest_trailer` takes it). -/
opaque trInReq (r tm : Loc) : IProp GF

/-- `http.NewRequest` of a streamed body whose `Read`s are handed the trailer map `tm`
(`streamHasTr`): `NewRequest_spec`, and the right to set the request's `Trailer` to `tm`. -/
def NewRequestTr_spec : Prop :=
  ∀ (meth u : GoString) (body : GoInterface) (tm : Loc) (Pre Φ : List w8 → Prop) (host path : GoString),
    u = urlOf host path → urlHostOk host → path.head? = some (W8 47) →
    (meth = go!"POST" ∨ meth = go!"GET") →
    ⊢ {{ streamHasTr (GF := GF) body tm Pre Φ }}
        (App (App (App (Val (@! _root_.Perennial.net.http.NewRequest)) (Val #meth)) (Val #u))
          (Val #body))
      {{ (r : Loc), RET (PairV #r #GoInterface.nil);
          reqOwn r ⟨meth, host, path, [], []⟩ ∗ reqStream r (.stream Pre Φ) ∗ trInReq r tm }}


/-- **A request body as `NewRequest` takes it, with a trailer map or not**: `bodyHas`; or, with the
trailer map `tm`, a stream whose `Read`s are handed it (`streamHasTr`). -/
@[reducible] def bodyHasT (rd : GoInterface) (otm : Option Loc) (K : Body) : IProp GF :=
  match otm, K with
  | none, K => bodyHas rd K
  | some tm, .stream Pre Φ => streamHasTr rd tm Pre Φ
  | some _, .fixed _ => iprop(False)

theorem bodyHasT_none (rd : GoInterface) (K : Body) :
    bodyHasT (GF := GF) rd none K = bodyHas rd K := rfl

/-- The right to set the request's `Trailer` to the map, if any. -/
def trInReqO (r : Loc) : Option Loc → IProp GF
  | none => iprop(True)
  | some tm => trInReq r tm

/-- `http.NewRequest` of a body with a trailer map or not (`NewRequest_spec`, `NewRequestTr_spec`). -/
def NewRequestT_spec : Prop :=
  ∀ (meth u : GoString) (body : GoInterface) (otm : Option Loc) (K : Body) (host path : GoString),
    u = urlOf host path → urlHostOk host → path.head? = some (W8 47) →
    (meth = go!"POST" ∨ meth = go!"GET") →
    ⊢ {{ bodyHasT (GF := GF) body otm K }}
        (App (App (App (Val (@! _root_.Perennial.net.http.NewRequest)) (Val #meth)) (Val #u))
          (Val #body))
      {{ (r : Loc), RET (PairV #r #GoInterface.nil);
          reqOwn r ⟨meth, host, path, [], K.bytes⟩ ∗ reqStream r K ∗ trInReqO r otm }}

/-- A header map is not `nil`. -/
theorem hdrOwn_not_nil (tm : Loc) (hs : List (GoString × GoString)) :
    hdrOwn (GF := GF) tm hs ⊢ ⌜tm ≠ null⌝ := by
  unfold hdrOwn hdrMap
  iintro ⟨%M, Hm, -, -⟩
  ihave %Hn := ownMap_not_nil _ _ _ $$ Hm
  ipureintro; exact Hn

/-- `v, ok := tm[k]` of a trailer map (any key). -/
theorem wp_lookup2_trMap (tm : Loc) (k : GoString) :
    {{ trMap (GF := GF) tm }}
      (App (App (Val (map.lookup2 go.string (go.GoType.SliceType go.string))) (Val #tm)) (Val #k))
    {{ (sl : GoSlice) (ok : Bool), RET (PairV #sl #ok); trMap tm }} := by
  iintro %Φ Hm HΦ
  iunfold trMap at Hm
  icases Hm with (%Hnil | ⟨%hs, Hh⟩)
  · subst Hnil
    rw [show (null : Loc) = map.nil from rfl]
    wp_pures
    iapply HΦ
    iunfold trMap; ileft; ipureintro; rfl
  · unfold hdrOwn hdrMap
    icases Hh with ⟨%M, Hm, #Hv, %Hn⟩
    wp_apply (wp_map_lookup2 go.string (go.GoType.SliceType go.string) tm M k (DFrac.own 1)) $$ [$Hm] as Hm
    iapply HΦ
    iunfold trMap; iright; iexists hs
    unfold hdrOwn hdrMap
    iexists M; iframe Hm Hv; ipureintro; exact Hn

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

/-- `textproto.MIMEHeader(hm).Values(k)` of a header map at any fraction: a read-only slice of
`k`'s values (the map's own slice: "The returned slice is not a copy"). -/
theorem wp_MIMEHeaderValues (hm : Loc) (dq : DFrac) (hs : List (GoString × GoString)) (k : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.net.textproto ∗ hdrMap hm dq hs }}
      (App (Val (hm @!! _root_.Perennial.net.textproto.MIMEHeader.ty @!! go!"Values")) (Val #k))
    {{ (sl : GoSlice), RET #sl; hdrMap hm dq hs ∗ ∃ vs : List GoString, sl ↦*□ vs }} := by
  wp_start as Hh
  unfold hdrMap
  icases Hh with ⟨%M, Hm, #Hv, %Hn⟩
  ihave %Hnn := ownMap_not_nil _ _ _ $$ Hm
  try wp_auto
  rw [decide_eq_false Hnn]
  try wp_auto
  wp_apply EtcdGrove.textproto.wp_CanonicalMIMEHeaderKey
  wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) hm M (canonKey k) dq) $$ Hm as Hm
  try wp_auto
  iapply HΦ
  isplitl [Hm]
  · iexists M; iframe Hm Hv; ipureintro; exact Hn
  cases hM : M !! canonKey k with
  | none =>
    simp only [Option.getD_none]
    iexists []; iapply ownSlice_nil
  | some sl =>
    simp only [Option.getD_some]
    iexists _
    iapply Hv $$ %(canonKey k) %sl %hM

/-- `(&p).Values(k)` of a trailer map (`nil` or a header map) at `p`: a read-only slice. -/
theorem wp_HeaderValuesPtr_tr (p tm : Loc) (k : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ p ↦ tm ∗ trMap tm }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.net.http.Header.ty @!! go!"Values"))
        (Val #k))
    {{ (sl : GoSlice), RET #sl; p ↦ tm ∗ trMap tm ∗ ∃ vs : List GoString, sl ↦*□ vs }} := by
  wp_start as ⟨Hp, Htr⟩
  ihave #Htp : isPkgInit (PROP := IProp GF) pkg_id.net.textproto $$ []
  · iPkgInit
  try wp_auto
  try rw [method_unfold (t := _root_.Perennial.net.http.Header.ty) (m := go!"Values")]
  try wp_auto
  iunfold trMap at Htr
  icases Htr with (%Hnil | ⟨%hs, Hh⟩)
  · subst Hnil
    try rw [method_unfold (t := _root_.Perennial.net.textproto.MIMEHeader.ty) (m := go!"Values")]
    try wp_auto
    try rw [decide_eq_true (show (null : Loc) = map.nil from rfl)]
    try wp_auto
    iapply HΦ
    iframe Hp
    isplitr
    · iunfold trMap; ileft; ipureintro; rfl
    iexists []; iapply ownSlice_nil
  · unfold hdrOwn
    wp_apply wp_MIMEHeaderValues tm (DFrac.own 1) hs k $$ [$Hh] as %sl ⟨Hh, #Hsl⟩
    try wp_auto
    iapply HΦ
    iframe Hp; iframe #
    iunfold trMap; iright; iexists hs; unfold hdrOwn; iexact Hh

end proof

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A received request's trailer, between its body's reads** (trust boundary; see the file
header): the request `r`'s `Trailer` field and its map (`nil`, or a header map) belong to its body's
reader, lent to whoever holds the reader between two `Read`s. Go's HTTP/1 server writes them only in
the body's `Read` that reads the chunked body's trailer section (`body.readTrailer`,
`mergeSetHeader(&rr.Trailer, Header(hdr))`, go1.27.3 `net/http/transfer.go`, which may also set the
field of a request that declared no trailer), in the goroutine reading the body; before the handler
runs it set the field to the declared keys' map (`fixTrailer`) or `nil`. -/
axiom bodyStream_trailer (r : Loc) (R : HReq) (rd : GoInterface) (Pre Φ : List w8 → Prop)
    (s : List w8) :
    reqAt (GF := GF) r R rd ∗ bodyStream rd Pre Φ s ⊢
      (∃ tm : Loc, reqF go!"Trailer" r ↦ tm ∗ trMap tm) ∗
      ((∃ tm : Loc, reqF go!"Trailer" r ↦ tm ∗ trMap tm) -∗ bodyStream rd Pre Φ s)

/-- **`http.NewRequest` of a body whose `Read`s are handed a trailer map** (trust boundary;
`NewRequestTr_spec`): what `NewRequest_ok` says, and the right to set the request's `Trailer` to
that map (`trInReq`). Go's `NewRequest` neither reads nor writes `Trailer` (it is left `nil`); the
right only records that the map's ownership is the body's stream's, which the transport holds while
it sends the request (see the file header). -/
axiom NewRequestTr_ok : NewRequestTr_spec (GF := GF)

/-- **A request's `Trailer` field, out of the request being built** (trust boundary; see the file
header): `reqRest` holds the field; it lends it, back with `nil` or the map the request's body's
stream holds (`trInReq`, spent). So when the request is sent, its trailer map is `nil` or owned by
the stream the transport reads (`transferWriter` reads its keys before the body's first `Read` and
its values after the body's `EOF`, `transfer.go`). -/
axiom reqRest_trailer (r : Loc) (R : HReq) :
    reqRest (GF := GF) r R ⊢ ∃ v : Loc, reqF go!"Trailer" r ↦ v ∗
      (∀ v' : Loc, reqF go!"Trailer" r ↦ v' -∗ (⌜v' = null⌝ ∨ trInReq r v') -∗ reqRest r R)

end axioms

section derived
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `NewRequestT_spec`, from `NewRequest_ok` and `NewRequestTr_ok`. -/
theorem NewRequestT_ok : NewRequestT_spec (GF := GF) := by
  intro meth u body otm K host path hu hh hp hm
  iintro !> %Ψ
  try iintro !>
  iintro Hb HΨ
  cases otm with
  | none =>
    iapply (NewRequest_ok meth u body K host path hu hh hp hm) $$ [Hb]
    · iexact Hb
    iintro !> %r ⟨Hr, Hs⟩
    iapply HΨ
    iframe Hr Hs
    unfold trInReqO; itrivial
  | some tm =>
    cases K with
    | fixed bs =>
      iexfalso; iexact Hb
    | stream Pre Φs =>
      iapply (NewRequestTr_ok meth u body tm Pre Φs host path hu hh hp hm) $$ [Hb]
      · iexact Hb
      iintro !> %r ⟨Hr, Hs, Ht⟩
      iapply HΨ
      iframe Hr Hs
      unfold trInReqO; iexact Ht

end derived

end http
end EtcdGrove
end Perennial
