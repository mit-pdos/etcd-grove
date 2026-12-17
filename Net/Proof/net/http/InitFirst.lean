/-
net/http's **first** initialization on a machine: its initializer, run when net/http is not yet
initialized, also returns what it leaves (`wp_init_first`, proved from `Init.lean`'s `wp_init_gen`,
#61 2026-12-16; until then an interim trust-boundary axiom): the zero
`defaultServeMux` (owned, the one exclusive part: the right to register is made from it), and
persistent facts about package variables it sets once and nothing writes again. Its shape is the
swiftpaxos kit's `RpcFirstInit` (`ownInitializing g`; `g pkg_id.net.http ⊢ False`: net/http not
initialized, so this runs once per machine), for net/http alone. (As an axiom, reviewed:
`notes/axiom-review/net-http-interim.md`, 2026-11-25.)

Each conjunct, from the line that sets it in the model's Go source `models/net/http` (go1.27.3's
`net/http` has the same initializers):

* `defaultServeMux` (`server.go:2613`, `var defaultServeMux ServeMux`, no initializer): the zero
  `ServeMux`, owned. Safe only while no other trusted spec writes the mux: a package whose
  initializer registers on `DefaultServeMux` (expvar, net/http/pprof, x/net/trace) needs a first-init
  spec that consumes it; a standard-shape `wp_initialize'` axiom for one would contradict this one.
* `use121` (`servemux121.go:27`, `var use121 bool`; set to `true` only by `init`, `servemux121.go:31-36`,
  the approved model `Net/TrustedCode/net/http.lean`): some boolean, `true` only if the run's
  `httpmuxgo121` setting is `"1"` (`godebugHttpmuxgo121`; the model's `init` stores `true` only then:
  httpdriver, 2026-11-25, so that under the environment premise `GodebugHttpmuxgo121Not1` the
  program learns `use121 = false`, #18's option (a)).
* `maxSlice` (`mapping.go:22`, `var maxSlice int = 8`, translated): `8`.
* `serveEnv` (`ServeLoopDefs.lean`): `testHookServerServe` `nil` (`server.go:3430`, no initializer,
  assigned only by net/http's tests) and `DefaultServeMux = &defaultServeMux` (`server.go:2611`,
  translated).
* `ctxKeys` (`ServeDefs.lean`): `ServerContextKey`, `LocalAddrContextKey` hold some pointer each
  (`server.go:245`, `server.go:251`: `&contextKey{...}`).
* `aLongTimeAgo` (`http.go:108`, `time.Unix(1, 0)`): some `time.Time`.
* `wPools`, `rPool` (`ServerConn.lean`): `bufioWriter2kPool`, `bufioWriter4kPool`, `bufioReaderPool`
  (`server.go:871-873`, `sync.Pool`, no initializer: zero, `New` nil) as pools of raw buffered
  writers (2048, 4096 bytes) and readers: translated since #61, allocated by the initializer, owned
  in `initRaw`, and made pools by Perennial's `init_Pool`, which chooses their predicates
  (`initFirstRes_of_raw`).

`readEnv` is not claimed: it follows from net/http's `isPkgInit` (`readEnv_of_init`).
`wp_init_first_mux` (proved) makes the right to register on `DefaultServeMux` (`muxOwn … []`) and
`httpSrvEnv` from it.

Until 2026-12-16 an interim trust-boundary axiom (#61 steps 2-3 proved it). Until 2026-11-25 its post was `muxOwn (globalAddr defaultServeMux) []`
over an invariant on the mux's tree alone, and it took `threadBound GF ≤ 2 ^ 30` (now
`wp_init_first_mux`'s, for the mux's reader-slot pools).
-/
module

public import Net.Proof.net.http.Init
public import Net.Proof.net.http.MuxDefs
public import Perennial.Proof.io.Base
public import Proof.internal.poll.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net.http

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem' : net.http.Assumptions]

/-- What net/http's first initialization leaves (see the file header). -/
def initFirstRes : IProp GF :=
  iprop(globalAddr net.http.defaultServeMux ↦ (zero_val net.http.ServeMux) ∗
    (∃ b : Bool, globalAddr net.http.use121 ↦□ b ∗ ⌜b = true → godebugHttpmuxgo121 = go!"1"⌝) ∗
    globalAddr net.http.maxSlice ↦□ (W64 8) ∗
    serveEnv ∗ ctxKeys ∗ (∃ tm : time.Time, globalAddr net.http.aLongTimeAgo ↦□ tm) ∗ wPools ∗ rPool)

omit [HasExt Net.netExt] in
/-- `initFirstRes` from what net/http's initializer leaves (`initRaw`): the pools' predicates chosen
by `sync.init_Pool` (their `New` is nil, so `newSpec` holds trivially). -/
theorem initFirstRes_of_raw : initRaw (GF := GF) ⊢ |={⊤}=> initFirstRes (GF := GF) (hG := hG) := by
  iintro Hraw
  iunfold initRaw at Hraw
  icases Hraw with ⟨Hm, #Hu, #Hms, #Hth, #Hdm, ⟨%sk, %lk, #Hsk, #Hlk⟩, #Htm, Hw2, Hw4, Hr⟩
  imod sync.init_Pool _ (zero_val sync.Pool) iprop(True) (wPoolP 2048) ⊤ rfl $$ [Hw2] with #HP2
  · iframe Hw2
    iunfold sync.newSpec
    ileft
    ipureintro
    rfl
  imod sync.init_Pool _ (zero_val sync.Pool) iprop(True) (wPoolP 4096) ⊤ rfl $$ [Hw4] with #HP4
  · iframe Hw4
    iunfold sync.newSpec
    ileft
    ipureintro
    rfl
  imod sync.init_Pool _ (zero_val sync.Pool) iprop(True) rPoolP ⊤ rfl $$ [Hr] with #HPr
  · iframe Hr
    iunfold sync.newSpec
    ileft
    ipureintro
    rfl
  imodintro
  iunfold initFirstRes
  iframe Hm Hu Hms Htm
  isplitr
  · iunfold serveEnv
    iframe Hth Hdm
  isplitr
  · iunfold ctxKeys
    iexists sk, lk
    iframe Hsk Hlk
  isplitr
  · iunfold wPools
    iframe HP2 HP4
  iunfold rPool
  iexact HPr

omit [HasExt Net.netExt] in
/-- **net/http's first initialization** (see the file header): its package fact, and
`initFirstRes`. From `wp_init_gen` (#61, 2026-12-16; until then an interim trust-boundary axiom). -/
theorem wp_init_first [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (g g' : GoString → IProp GF)
    (hnot : g pkg_id.net.http ⊢ iprop(False))
    (Hinit : GetIsPkgInitProp pkg_id.net.http g')
    (hsame : ∀ p, p ≠ pkg_id.net.http → g' p = g p) :
    {{ ownInitializing g }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing g' ∗ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗
        initFirstRes (GF := GF) (hG := hG) }} := by
  have hAB : ∀ p, g p ⊢ g' p := fun p => by
    by_cases h : p = pkg_id.net.http
    · subst h; exact hnot.trans false_elim
    · rw [hsame p h]
  exact wp_init_gen g g' _ (by iintro ⟨-, H⟩; iexfalso; iapply hnot $$ H) initFirstRes_of_raw hAB Hinit

/-- `poll.ErrDeadlineExceeded` holds some error, for good (internal/poll's package fact). -/
theorem pollDeadline_of_init : isPkgInit (PROP := IProp GF) pkg_id.internal.poll ⊢
    ∃ e : GoInterface, globalAddr internal.poll.ErrDeadlineExceeded ↦□ e := by
  refine (isPkgInit_access (PROP := IProp GF) pkg_id.internal.poll).trans ?_
  show iprop((∃ e : GoInterface, typedPointsto (globalAddr internal.poll.ErrNoDeadline) e DFrac.discard) ∗
    (∃ x : Loc, typedPointsto (globalAddr internal.poll.ErrDeadlineExceeded)
      (interface.mkOk (go.GoType.PointerType internal.poll.DeadlineExceededError.ty) #x) DFrac.discard) ∗
    (∃ x : Loc, typedPointsto (globalAddr internal.poll.ErrFileClosing)
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard)) ⊢ _
  iintro ⟨-, ⟨%x, #He⟩, -⟩
  iexists _
  iexact He

/-- `readEnv` from net/http's package fact: io's errors (`httpEnv` holds io's fact) and internal/poll's
`ErrDeadlineExceeded` (net's dependency). -/
theorem readEnv_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.net.http ⊢ readEnv (GF := GF) := by
  iintro #H
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hpoll : isPkgInit (PROP := IProp GF) pkg_id.internal.poll $$ []
  · iPkgInit
  ihave #Hi := io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, #HEOF, #HUEOF, -⟩
  ihave #Hed := pollDeadline_of_init $$ Hpoll
  iunfold readEnv
  iframe #

/-- net/http's first initialization, with the right to register on `DefaultServeMux` (no pattern
registered) and the server's variables: from `wp_init_first` and `muxOwnS_init` (the reader-slot pools
of the mux's lock need the machine's thread bound). -/
theorem wp_init_first_mux [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (g g' : GoString → IProp GF)
    (hnot : g pkg_id.net.http ⊢ iprop(False))
    (Hinit : GetIsPkgInitProp pkg_id.net.http g')
    (hsame : ∀ p, p ≠ pkg_id.net.http → g' p = g p) :
    {{ ownInitializing g ∗ ⌜threadBound GF ≤ 2 ^ 30⌝ }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing g' ∗ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗
        muxOwn (GF := GF) (hG := hG) (globalAddr net.http.defaultServeMux) [] ∗
        httpSrvEnv (GF := GF) }} := by
  iintro %Φ ⟨Hown, %Hb⟩ HΦ
  iapply wp_fupd
  iapply (wp_init_first g g' hnot Hinit hsame) $$ Hown
  inext
  iintro ⟨Hown, #Hpkg, Hres⟩
  iunfold initFirstRes at Hres
  icases Hres with ⟨Hm, ⟨%b, #Hu, %_⟩, #Hms, #Hse, #Hck, #Htm, #Hwp, #Hrp⟩
  imod muxOwnS_init (GF := GF) (hG := hG) (E := ⊤) _ b (W64 8) Hb $$ Hm Hu Hms with Hmux
  imodintro
  iapply HΦ
  iframe Hown
  iframe #
  isplitl [Hmux]
  · iunfold muxOwn; iframe Hmux; iexact Hse
  iunfold httpSrvEnv
  iframe #
  isplitl []
  · iapply httpEnv_access $$ Hpkg
  iapply readEnv_of_init $$ Hpkg
end init

end net.http
end Perennial
