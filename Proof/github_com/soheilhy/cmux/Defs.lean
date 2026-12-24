/-
**The vocabulary of `github.com/soheilhy/cmux`'s specs** (v0.1.5; real start-up, 2026-12-24): one listener shared by
several servers, each connection given to the first whose matcher takes it from its first bytes.

* A matcher (`cmux.matcherOk f V M`): reads some bytes of the connection and answers. `V` is what is known of every
  prefix of what the client sends (`cmux.sentOk`: from the protocol); `M` what a match shows of the bytes read.
* The mux: `cmux.muxOpen m l la P Q`, exclusive, the mux `m` over the listener `l` at `la`, not serving yet: `Match`
  takes it and gives it back. `cmux.muxOpen_start` ends that phase: `cmux.muxServe m la P Q`, the right to call `Serve`,
  once, and `cmux.muxClosable m`, persistent: any thread may call `Close`, also while `Serve` runs. The split is where
  Go needs it: `Match` writes `m.sls` without the mutex, `Serve` and `Close` read it. `cmux.muxOpen_root` gives `l` back
  instead (`embed` makes a mux it does not use when it serves gRPC only, `serve.go`).
* The listener `Match` returns meets the contract of `Proof/net/ListenerOk.lean`, its connections `cmux.muxAccepted`:
  `netAccepted`, and the bytes the matcher saw were sent. Its `Close` is the root listener's: a server that closes it
  ends `m.Serve`, and so does anyone who closes the root listener (`lisClosable`).
* The reader of a connection keeps what the matchers read (`cmux.sniffRd`, `cmux.sniffReady`), and returns it again to
  the next matcher and then to the server.

`HandleError` and `SetReadTimeout` have no spec: with either called, the facts here about the fields would change;
`embed` calls neither.
-/
module

public import Proof.github_com.soheilhy.cmux.PkgInit
public import Proof.net.ListenerFwd
public import Perennial.Proof.bytes.BufferBasics
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Proof.sync.Base
public import Perennial.Proof.TokSet

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-! ### Matchers -/

/-- **The matcher `f`**: called on a reader `r` at the start of the connection's bytes (`S`, its state by the bytes read
and whether it failed or ended; every state's bytes meet `V`), it returns, having read some `R`; if it matches, `M R`. It needs nothing else of `r`
than its `Read`. -/
def cmux.matcherOk (f : cmux.Matcher) (V M : List w8 → Prop) : IProp GF :=
  iprop(□ ∀ (r : GoInterfaceOk) (N : Nat → IProp GF) (S : RdSt → List w8 → IProp GF),
    {{ connReadOk r N S ∗ □ N 0 ∗ □ (∀ e R, S e R -∗ S e R ∗ ▷ ⌜V R⌝) ∗ S .live [] }}
      (App (Val #f) (Val #(GoInterface.ok r)))
    {{ (b : Bool), RET #b; ∃ e R, S e R ∗ ⌜b = true → M R⌝ }})

instance cmux.matcherOk_persistent (f : cmux.Matcher) (V M : List w8 → Prop) :
    Persistent (cmux.matcherOk (GF := GF) f V M) := by
  unfold cmux.matcherOk; infer_instance

/-- The same for a `MatchWriter` that does not use the writer it is given (what `Match` makes of a matcher). One that
writes to the connection has no spec: `embed` uses none. -/
def cmux.matchWriterOk (f : cmux.MatchWriter) (V M : List w8 → Prop) : IProp GF :=
  iprop(□ ∀ (wi : GoInterface) (r : GoInterfaceOk) (N : Nat → IProp GF) (S : RdSt → List w8 → IProp GF),
    {{ connReadOk r N S ∗ □ N 0 ∗ □ (∀ e R, S e R -∗ S e R ∗ ▷ ⌜V R⌝) ∗ S .live [] }}
      (App (App (Val #f) (Val #wi)) (Val #(GoInterface.ok r)))
    {{ (b : Bool), RET #b; ∃ e R, S e R ∗ ⌜b = true → M R⌝ }})

instance cmux.matchWriterOk_persistent (f : cmux.MatchWriter) (V M : List w8 → Prop) :
    Persistent (cmux.matchWriterOk (GF := GF) f V M) := by
  unfold cmux.matchWriterOk; infer_instance

/-- **What a client of a listener at `la` has sent, at any time, meets `V`**, by the protocols `P`. For `V` always true
it holds of every protocol (`cmux.sentOk_true`). -/
def cmux.sentOk (la : GoString) (P : GoString → Proto GF) (V : List w8 → Prop) : IProp GF :=
  iprop(□ ∀ (a : GoString) (cn : Nat) (R : List w8), ⌜addrOk a = true ∧ lisAccepts la a⌝ -∗
    protoPrefix (P a) cn R -∗ ⌜V R⌝)

instance cmux.sentOk_persistent (la : GoString) (P : GoString → Proto GF) (V : List w8 → Prop) :
    Persistent (cmux.sentOk la P V) := by
  unfold cmux.sentOk; infer_instance

theorem cmux.sentOk_true (la : GoString) (P : GoString → Proto GF) : ⊢ cmux.sentOk la P (fun _ => True) := by
  unfold cmux.sentOk
  iintro !> %a %cn %R - -
  ipureintro; trivial

/-- **What a listener of the mux accepts**: `netAccepted`, and some `R` with `M R`, which its matcher saw, was sent
first. The server reads the connection from its start. -/
def cmux.muxAccepted (la : GoString) (P Q : GoString → Proto GF) (M : List w8 → Prop) (c : GoInterface) : IProp GF :=
  iprop(∃ (a : GoString) (cn : Nat) (R : List w8), ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
    netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a ∗ netConnOk c cn (P a) (Q a) ∗
    sentLb (Gg := hG.goose_globalGS) cn false R ∗ ⌜M R⌝)

theorem cmux.muxAccepted_netAccepted (la : GoString) (P Q : GoString → Proto GF) (M : List w8 → Prop)
    (c : GoInterface) : cmux.muxAccepted la P Q M c ⊢ netAccepted la P Q c := by
  unfold cmux.muxAccepted netAccepted
  iintro ⟨%a, %cn, %R, %ha, #Hat, Hc, -, -⟩
  iexists a, cn
  iframe Hat Hc
  ipureintro; exact ha

/-! ### The reader of a connection -/

/-- `b`, a `*bufferedReader`, reads from `ii`. -/
def cmux.isBufSrc (b : Loc) (ii : GoInterfaceOk) : IProp GF :=
  b.[cmux.bufferedReader, go!"source"] ↦□ GoInterface.ok ii

instance cmux.isBufSrc_persistent (b : Loc) (ii : GoInterfaceOk) : Persistent (cmux.isBufSrc (GF := GF) b ii) := by
  unfold cmux.isBufSrc; infer_instance

/-- **The reader has returned `R` since the last `reset(sn)`**, the source's state `Rd` (by all the bytes `B` ever read from
it). The first `n` bytes of `B` are replayed, `rd` of them so far; then it reads the source, and keeps those bytes too
if it is sniffing. It failed or ended (`e`) once the source has (`d`; it may have ended since) and the replay is over: after an error met while
sniffing, the kept bytes are replayed first. No error is ever kept: the source returns none with bytes, and fails again. -/
def cmux.sniffRd (b : Loc) (Rd : RdSt → List w8 → IProp GF) (sn : Bool) (e : RdSt) (R : List w8) : IProp GF :=
  iprop(∃ (d : RdSt) (B Bf : List w8) (n rd : w64), Rd d B ∗
    b.[cmux.bufferedReader, go!"bufferRead"] ↦ rd ∗ b.[cmux.bufferedReader, go!"bufferSize"] ↦ n ∗
    b.[cmux.bufferedReader, go!"sniffing"] ↦ sn ∗ b.[cmux.bufferedReader, go!"lastErr"] ↦ interface.nil ∗
    bytes.ownBuffer (b.[cmux.bufferedReader, go!"buffer"]) Bf ∗
    ⌜0 ≤ sint.Z rd ∧ (sn = true → Bf = B) ∧ (e ≠ .live → (d = e ∨ d = .ended) ∧ sint.Z rd = sint.Z n) ∧
      ((sint.Z rd < sint.Z n ∧ sint.Z n = B.length ∧ Bf = B ∧ R = B.take (sint.nat rd)) ∨
        (sint.Z rd = sint.Z n ∧ R = B))⌝)

/-- **All that was read from the source is kept**: what `reset` needs. -/
def cmux.sniffReady (b : Loc) (Rd : RdSt → List w8 → IProp GF) : IProp GF :=
  iprop(∃ (d : RdSt) (B : List w8) (n rd : w64) (sn : Bool), Rd d B ∗
    b.[cmux.bufferedReader, go!"bufferRead"] ↦ rd ∗ b.[cmux.bufferedReader, go!"bufferSize"] ↦ n ∗
    b.[cmux.bufferedReader, go!"sniffing"] ↦ sn ∗ b.[cmux.bufferedReader, go!"lastErr"] ↦ interface.nil ∗
    bytes.ownBuffer (b.[cmux.bufferedReader, go!"buffer"]) B)

/-- A reader that sniffed can be reset. -/
theorem cmux.sniffRd_ready (b : Loc) (Rd : RdSt → List w8 → IProp GF) (e : RdSt) (R : List w8) :
    cmux.sniffRd b Rd true e R ⊢ cmux.sniffReady b Rd := by
  unfold cmux.sniffRd cmux.sniffReady
  iintro ⟨%d, %B, %Bf, %n, %rd, HB, H1, H2, H3, H4, H5, %h⟩
  obtain rfl := h.2.1 rfl
  iexists d, Bf, n, rd, true
  iframe

/-- What the reader returned was sent, as what its source returned. -/
theorem cmux.sniffRd_law (b : Loc) (cn : Nat) (P : Proto GF) (Rd : RdSt → List w8 → IProp GF) (sn : Bool) :
    connReadLaw cn P Rd ⊢ connReadLaw cn P (cmux.sniffRd b Rd sn) := by
  unfold connReadLaw
  iintro #HL !> %e %R H
  iunfold cmux.sniffRd at H
  icases H with ⟨%d, %B, %Bf, %n, %rd, HB, H1, H2, H3, H4, H5, %h⟩
  have hR : R <+: B := by
    rcases h.2.2.2 with h' | h'
    · rw [h'.2.2.2]; exact List.take_prefix _ _
    · rw [h'.2]; exact List.prefix_refl _
  ihave ⟨HB, #HP, #Hs⟩ := HL $$ %d %B HB
  isplitl
  · unfold cmux.sniffRd
    iexists d, B, Bf, n, rd
    iframe
    ipureintro; exact h
  isplit
  · inext; iapply protoPrefix_le hR $$ HP
  · iapply sentLb_le cn false R hR $$ Hs

/-- `mc`, a `*MuxConn`, wraps the connection `ii`. -/
def cmux.isMuxConn (mc : Loc) (ii : GoInterfaceOk) : IProp GF :=
  iprop(mc.[cmux.MuxConn, go!"Conn"] ↦□ GoInterface.ok ii ∗ cmux.isBufSrc (mc.[cmux.MuxConn, go!"buf"]) ii)

instance cmux.isMuxConn_persistent (mc : Loc) (ii : GoInterfaceOk) : Persistent (cmux.isMuxConn (GF := GF) mc ii) := by
  unfold cmux.isMuxConn; infer_instance

/-! ### The mux -/

/-- The invariant of a mux listener's channel of connections: its buffer's connections, each with `C`. It is closed only
when no goroutine that sends to it is left (`γs` counts them), by the holder of `γc`. -/
def cmux.conncInv (γ : ChanNames) (γs γc : GName) (C : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ s : ChanState GoInterface, ownChan γ GoInterface s ∗
    match s with
    | .Buffered vs => iprop([∗list] v ∈ vs, C v)
    | .Closed vs => iprop(([∗list] v ∈ vs, C v) ∗ ownTokAuthDfrac γs DFrac.discard 0 ∗ ghostVar γc 1 ())
    | _ => iprop(False))

/-- `ch`, a mux listener's channel of connections. -/
def cmux.isConnc (ch : Loc) (γ : ChanNames) (γs γc : GName) (C : GoInterface → IProp GF) : IProp GF :=
  iprop(isChan ch γ GoInterface ∗ inv nroot (cmux.conncInv γ γs γc C))

instance cmux.isConnc_persistent (ch : Loc) (γ : ChanNames) (γs γc : GName) (C : GoInterface → IProp GF) :
    Persistent (cmux.isConnc ch γ γs γc C) := by
  unfold cmux.isConnc; infer_instance

/-- One element of `m.sls`: a listener made by `Match`, and its matchers. -/
def cmux.isEntry (l : GoInterface) (γs : GName) (la : GoString) (P Q : GoString → Proto GF)
    (e : cmux.matchersListener) : IProp GF :=
  iprop(∃ (V M : List w8 → Prop) (fs : List cmux.MatchWriter) (γ : ChanNames) (γc : GName), ⌜e.l'.Listener' = l⌝ ∗
    cmux.isConnc e.l'.connc' γ γs γc (cmux.muxAccepted la P Q M) ∗
    e.ss' ↦*□ fs ∗ ([∗list] f ∈ fs, cmux.matchWriterOk f V M) ∗ cmux.sentOk la P V)

instance cmux.isEntry_persistent (l : GoInterface) (γs : GName) (la : GoString) (P Q : GoString → Proto GF)
    (e : cmux.matchersListener) : Persistent (cmux.isEntry l γs la P Q e) := by
  unfold cmux.isEntry; infer_instance

/-- The right to close the element's channel of connections (exclusive), which `Serve` does as it returns. -/
def cmux.entryClose (γs : GName) (la : GoString) (P Q : GoString → Proto GF) (e : cmux.matchersListener) : IProp GF :=
  iprop(∃ (M : List w8 → Prop) (γ : ChanNames) (γc : GName),
    cmux.isConnc e.l'.connc' γ γs γc (cmux.muxAccepted la P Q M) ∗ ghostVar γc 1 ())

/-- The channels `closeDoneChans` closes. -/
def cmux.donecs (donec : Loc) (es : List cmux.matchersListener) : List Loc :=
  donec :: es.map (fun e => e.l'.donec')

/-- What the mutex guards: each of these channels is open, and may be closed by who holds this, or closed. -/
def cmux.donecSt (d : Loc) : IProp GF :=
  iprop(∃ γ : ChanNames, ownBroadcastChan d γ iprop(True) .Pending ∨ ownBroadcastChan d γ iprop(True) .Done)

/-- The fields of the mux that are never written after `New` (`HandleError` and `SetReadTimeout` are not called): the
listener `l`; an error handler that answers `true`, `New`'s; no read timeout. -/
def cmux.muxFields (m : Loc) (l : GoInterface) (donec : Loc) : IProp GF :=
  iprop(∃ (errh : cmux.ErrorHandler) (γd : ChanNames), m.[cmux.cMux, go!"root"] ↦□ l ∗
    m.[cmux.cMux, go!"bufLen"] ↦□ W64 1024 ∗ m.[cmux.cMux, go!"errh"] ↦□ errh ∗
    m.[cmux.cMux, go!"readTimeout"] ↦□ (W64 0 : time.Duration) ∗ m.[cmux.cMux, go!"donec"] ↦□ donec ∗
    ownBroadcastChan donec γd iprop(True) .Unknown ∗ lisClosable l ∗
    □ ∀ (e : GoInterface) (Φ : val → IProp GF), ▷ Φ #true -∗ WP (App (Val #errh) (Val #e)) {{ Φ }})

instance cmux.muxFields_persistent (m : Loc) (l : GoInterface) (donec : Loc) :
    Persistent (cmux.muxFields (GF := GF) m l donec) := by
  unfold cmux.muxFields; infer_instance

/-- **The mux `m` over the listener `l` at `la`, before it serves** (exclusive): `Match` may be called. It holds the right
to serve `l`. -/
def cmux.muxOpen (m : Loc) (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) : IProp GF :=
  iprop(∃ (donec : Loc) (sls : GoSlice) (es : List cmux.matchersListener) (γs : GName),
    cmux.muxFields m l donec ∗ m.[cmux.cMux, go!"mu"] ↦ (zero_val sync.Mutex) ∗
    m.[cmux.cMux, go!"sls"] ↦ sls ∗ sls ↦* es ∗ ownSliceCap cmux.matchersListener sls (DFrac.own 1) ∗
    ([∗list] e ∈ es, cmux.isEntry l γs la P Q e) ∗
    ([∗list] d ∈ cmux.donecs donec es, cmux.donecSt d) ∗ ([∗list] e ∈ es, cmux.entryClose γs la P Q e) ∗ ownTokAuth γs 0 ∗
    lisServe l (netAccepted la P Q))

/-- The mux once no listener is added (persistent). -/
def cmux.isMux (m : Loc) (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) (γs : GName) (donec : Loc)
    (es : List cmux.matchersListener) : IProp GF :=
  iprop(∃ (sls : GoSlice) (γm : internal.sync.LockNames), cmux.muxFields m l donec ∗
    m.[cmux.cMux, go!"sls"] ↦□ sls ∗ sls ↦*□ es ∗ ([∗list] e ∈ es, cmux.isEntry l γs la P Q e) ∗
    sync.isMutex γm (m.[cmux.cMux, go!"mu"]) ([∗list] d ∈ cmux.donecs donec es, cmux.donecSt d))

instance cmux.isMux_persistent (m : Loc) (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) (γs : GName)
    (donec : Loc) (es : List cmux.matchersListener) : Persistent (cmux.isMux m l la P Q γs donec es) := by
  unfold cmux.isMux; infer_instance

/-- **The right to call `m.Serve()`**, once (exclusive). -/
def cmux.muxServe (m : Loc) (la : GoString) (P Q : GoString → Proto GF) : IProp GF :=
  iprop(∃ (l : GoInterface) (γs : GName) (donec : Loc) (es : List cmux.matchersListener),
    cmux.isMux m l la P Q γs donec es ∗ ([∗list] e ∈ es, cmux.entryClose γs la P Q e) ∗ ownTokAuth γs 0 ∗ lisServe l (netAccepted la P Q))

/-- **Any thread may call `m.Close()`**, at any time and any number of times (persistent). -/
def cmux.muxClosable (m : Loc) : IProp GF :=
  iprop(∃ (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) (γs : GName) (donec : Loc)
    (es : List cmux.matchersListener), cmux.isMux m l la P Q γs donec es)

instance cmux.muxClosable_persistent (m : Loc) : Persistent (cmux.muxClosable (GF := GF) m) := by
  unfold cmux.muxClosable; infer_instance

/-- **No listener is added any more**: the mux may be served, and closed. -/
theorem cmux.muxOpen_start (m : Loc) (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) :
    cmux.muxOpen m l la P Q ⊢ |={⊤}=> cmux.muxServe m la P Q ∗ cmux.muxClosable m := by
  unfold cmux.muxOpen
  iintro ⟨%donec, %sls, %es, %γs, #Hf, Hmu, Hsls, Hes, -, #HE, Hd, Hc, Ht, Hl⟩
  ipersist Hsls
  ipersist Hes
  imod sync.init_Mutex iprop([∗list] d ∈ cmux.donecs donec es, cmux.donecSt d) ⊤ _ $$ Hmu [Hd] with ⟨%γm, #Hm⟩
  · inext; iexact Hd
  ihave #HM : cmux.isMux m l la P Q γs donec es $$ []
  · unfold cmux.isMux
    iexists sls, γm
    iframe Hf Hsls Hes HE Hm
  imodintro
  isplitl
  · unfold cmux.muxServe
    iexists l, γs, donec, es
    iframe HM Hc Ht Hl
  · unfold cmux.muxClosable
    iexists l, la, P, Q, γs, donec, es
    iexact HM

/-- **A mux that is not served gives its listener back.** -/
theorem cmux.muxOpen_root (m : Loc) (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) :
    cmux.muxOpen m l la P Q ⊢ lisServe l (netAccepted la P Q) := by
  unfold cmux.muxOpen
  iintro ⟨%donec, %sls, %es, %γs, -, -, -, -, -, -, -, -, -, Hl⟩
  iexact Hl

end defs

end EtcdGrove
end Perennial
