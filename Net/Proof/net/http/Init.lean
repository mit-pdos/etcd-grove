/-
The initializer of `net/http` (the part `Net/`'s model, `models/net/http`): its `wp_initialize'`,
**proved** (#61 steps 2-3, 2026-12-16; until then an interim trust-boundary axiom), and its package
fact `httpEnv` (`PkgInit.lean`). Taken by the generated initializers of the part's packages that
import it (as an external initializer: `etc/gen-init.py`'s `NET_HAND_INITS`, registered in
`Proof/runtime/PkgInitNet.lean`), so that a top-level statement over a program importing it
(`examples/net/rpcdriver`) has no premise for it. `Dsverify/` keeps its hypothesis
(`Dsverify/Proof/net/http/Init.lean`'s `InitHyp`, a premise of the kits' statements) over its own
`True` fact.

`wp_init_gen` runs the initializer in either case (net/http initialized or not, as
`EtcdGrove.wp_package_init_gen`): its variables' allocations, its imports' initializers (the part's
generated `Init.lean` for `net/textproto`, `mime/multipart`, `net/http/internal{,/ascii}`, httpguts;
the main tree's for `bufio`, `net`, `net/url`, `path`, `crypto/tls`, `runtime`; Perennial's for the
rest), its translated variable initializers (`errors.New` of constants, `time.Unix(1, 0)`, `&contextKey{...}`,
`[]byte("\r\n")`, a map literal, `make(map[string]int)`, `noBody{}`, loads of `net/http/internal`'s
errors; the variables nothing translated reads are skipped, `Net/Code/net/http.toml`), the trusted
no-op `httpmuxgo121.init`, and its two `init` functions, both trusted (`Net/TrustedCode/net/http.lean`):
`init.«0»` (does nothing, Upamanyu's decision of 2026-11-30) and `init.«1»` (may set `use121`). On a
first run it also returns `initRaw`, what the initializer leaves that a first-initialization spec
claims (`InitFirst.lean`'s `wp_init_first`, from it).
-/
module

public import Net.Proof.net.http.PkgInit
public import Net.Proof.net.textproto.Init
public import Net.Proof.mime.multipart.Init
public import Net.Proof.net.http.internal.ascii.Init
public import Net.Proof.net.http.internal.Init
public import Net.Proof.vendor.golang_org.x.net.http.httpguts.Init
public import Proof.bufio.Init
public import Proof.net.Init
public import Proof.net.url.Init
public import Proof.path.Init
public import Proof.crypto.tls.Init
public import Proof.runtime.Init
public import Proof.runtime.PkgInitFirst
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.errors.NewVar
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.log.Link
public import Perennial.Proof.slices.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.time.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.math.Link
public import Perennial.Proof.sort.Link
public import Perennial.Proof.maps.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net.http

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem' : net.http.Assumptions]

/-- What net/http's initializer leaves that its first-initialization spec claims (`InitFirst.lean`'s
`initFirstRes` is made from it): the zero `defaultServeMux`, owned; `use121`, `true` only if the
run's `httpmuxgo121` setting is `"1"`; `maxSlice`; `testHookServerServe` nil and `DefaultServeMux =
&defaultServeMux`; the two context keys; `aLongTimeAgo`; and the three `bufio` pools, zero and owned
(their predicates are chosen by `init_Pool`, `InitFirst.lean`). -/
def initRaw : IProp GF :=
  iprop(globalAddr net.http.defaultServeMux ↦ (zero_val net.http.ServeMux) ∗
    (∃ b : Bool, globalAddr net.http.use121 ↦□ b ∗ ⌜b = true → godebugHttpmuxgo121 = go!"1"⌝) ∗
    globalAddr net.http.maxSlice ↦□ (W64 8) ∗
    globalAddr net.http.testHookServerServe ↦□ (func.nil : GoFunc) ∗
    globalAddr net.http.DefaultServeMux ↦□ globalAddr net.http.defaultServeMux ∗
    (∃ sk lk : Loc, globalAddr net.http.ServerContextKey ↦□ sk ∗
      globalAddr net.http.LocalAddrContextKey ↦□ lk) ∗
    (∃ tm : time.Time, globalAddr net.http.aLongTimeAgo ↦□ tm) ∗
    globalAddr net.http.bufioWriter2kPool ↦ (zero_val sync.Pool) ∗
    globalAddr net.http.bufioWriter4kPool ↦ (zero_val sync.Pool) ∗
    globalAddr net.http.bufioReaderPool ↦ (zero_val sync.Pool))

/-- The trusted `init.«1»`'s model (`Net/TrustedCode/net/http.lean`): from `use121` false, it leaves it
`true` only if the run's `httpmuxgo121` setting is `"1"`. -/
theorem wp_init_1 :
    {{ (globalAddr net.http.use121 ↦ false : IProp GF) }} (App (Val init.«1».impl) (Val #()))
    {{ RET #(); ∃ b : Bool, globalAddr net.http.use121 ↦ b ∗
        ⌜b = true → godebugHttpmuxgo121 = go!"1"⌝ }} := by
  wp_start as Hu
  unfold net.http.use121
  by_cases hg : godebugHttpmuxgo121 = go!"1"
  · rw [show decide (godebugHttpmuxgo121 = go!"1") = true from decide_eq_true hg]
    wp_auto
    wp_apply wp_ArbitraryInt as %n -
    try wp_auto
    by_cases hn : n = W64 0
    · rw [show decide (n = W64 0) = true from decide_eq_true hn]
      wp_auto
      iapply HΦ
      iexists true
      iframe Hu
      ipureintro
      intro
      exact hg
    · rw [show decide (n = W64 0) = false from decide_eq_false hn]
      wp_auto
      iapply HΦ
      iexists false
      iframe Hu
      ipureintro
      intro h
      cases h
  · rw [show decide (godebugHttpmuxgo121 = go!"1") = false from decide_eq_false hg]
    wp_auto
    iapply HΦ
    iexists false
    iframe Hu
    ipureintro
    intro h
    cases h

/-- net/http's initializer, in either case: run when net/http is not initialized, it returns `R`
(`hR`, from `initRaw`); when it is already initialized, `hdone` gives the post from what the table
`gA` holds. -/
theorem wp_init_gen [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (gA gB : GoString → IProp GF) (R : IProp GF)
    (hdone : iprop(ownInitializing gA ∗ gA pkg_id.net.http) ⊢
      iprop(ownInitializing gB ∗ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ R))
    (hR : initRaw (GF := GF) ⊢ |={⊤}=> R) (hAB : ∀ p, gA p ⊢ gB p)
    (Hinit : GetIsPkgInitProp pkg_id.net.http gB) :
    {{ ownInitializing gA }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing gB ∗ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ R }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_gen (R := R) (hdone := hdone) (hAB := hAB)
    (heq := Hinit.1) $$ [Hown]
  · iframe Hown
    iintro Hown
    wp_auto
    iapply wp_fupd
    wp_apply wp_GlobalAlloc (V := GoInterface) ErrBodyReadAfterClose go.error as HErrBodyReadAfterClose
    wp_apply wp_GlobalAlloc (V := Loc) excludedHeadersNoBody _ as HexcludedHeadersNoBody
    wp_apply wp_GlobalAlloc (V := GoInterface) errMessageTooLarge go.error as HerrMessageTooLarge
    wp_apply wp_GlobalAlloc (V := Loc) uniqNameNext _ as HuniqNameNext
    wp_apply wp_GlobalAlloc (V := sync.Mutex) uniqNameMu _ as HuniqNameMu
    wp_apply wp_GlobalAlloc (V := GoInterface) ErrServerClosed go.error as HErrServerClosed
    wp_apply wp_GlobalAlloc (V := GoFunc) testHookServerServe _ as HtestHookServerServe
    wp_apply wp_GlobalAlloc (V := net.http.ServeMux) defaultServeMux _ as HdefaultServeMux
    wp_apply wp_GlobalAlloc (V := Loc) DefaultServeMux _ as HDefaultServeMux
    wp_apply wp_GlobalAlloc (V := GoInterface) ErrAbortHandler go.error as HErrAbortHandler
    wp_apply wp_GlobalAlloc (V := time.Duration) rstAvoidanceDelay _ as HrstAvoidanceDelay
    wp_apply wp_GlobalAlloc (V := GoInterface) errTooLarge go.error as HerrTooLarge
    wp_apply wp_GlobalAlloc (V := sync.Pool) bufioWriter4kPool _ as Hw4k
    wp_apply wp_GlobalAlloc (V := sync.Pool) bufioWriter2kPool _ as Hw2k
    wp_apply wp_GlobalAlloc (V := sync.Pool) bufioReaderPool _ as Hrp
    wp_apply wp_GlobalAlloc (V := GoSlice) crlf _ as Hcrlf
    wp_apply wp_GlobalAlloc (V := Loc) LocalAddrContextKey _ as HLocalAddrContextKey
    wp_apply wp_GlobalAlloc (V := Loc) ServerContextKey _ as HServerContextKey
    wp_apply wp_GlobalAlloc (V := GoInterface) ErrContentLength go.error as HErrContentLength
    wp_apply wp_GlobalAlloc (V := GoInterface) ErrHijacked go.error as HErrHijacked
    wp_apply wp_GlobalAlloc (V := GoInterface) ErrBodyNotAllowed go.error as HErrBodyNotAllowed
    wp_apply wp_GlobalAlloc (V := Bool) use121 go.bool as Huse121
    wp_apply wp_GlobalAlloc (V := w64) maxSlice go.int as HmaxSlice
    wp_apply wp_GlobalAlloc (V := net.http.noBody) NoBody _ as HNoBody
    wp_apply wp_GlobalAlloc (V := time.Time) aLongTimeAgo _ as HaLongTimeAgo
    wp_apply _root_.Perennial.runtime.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_runtime⟩
    wp_apply _root_.Perennial.maps.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_maps⟩
    wp_apply _root_.Perennial.bufio.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_bufio⟩
    wp_apply _root_.Perennial.sort.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_sort⟩
    wp_apply _root_.Perennial.path.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_path⟩
    wp_apply _root_.Perennial.net.http.internal.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_net_http_internal⟩
    wp_apply _root_.Perennial.math.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_math⟩
    wp_apply _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_strconv⟩
    wp_apply _root_.Perennial.net.textproto.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_net_textproto⟩
    wp_apply _root_.Perennial.mime.multipart.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_mime_multipart⟩
    wp_apply _root_.Perennial.net.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_net⟩
    wp_apply _root_.Perennial.vendor.golang_org.x.net.http.httpguts.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_vendor_golang_org_x_net_http_httpguts⟩
    wp_apply _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_time⟩
    wp_apply _root_.Perennial.sync.atomic.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_sync_atomic⟩
    wp_apply _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_sync⟩
    wp_apply _root_.Perennial.strings.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_strings⟩
    wp_apply _root_.Perennial.slices.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_slices⟩
    wp_apply _root_.Perennial.net.url.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_net_url⟩
    wp_apply _root_.Perennial.net.http.internal.ascii.wp_initialize' _ Hinit.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_net_http_internal_ascii⟩
    wp_apply _root_.Perennial.log.wp_initialize' _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_log⟩
    wp_apply _root_.Perennial.io.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H_io⟩
    wp_apply _root_.Perennial.fmt.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #H_fmt⟩
    wp_apply _root_.Perennial.errors.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #H_errors⟩
    wp_apply _root_.Perennial.crypto.tls.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #H_crypto_tls⟩
    wp_apply _root_.Perennial.context.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #H_context⟩
    ihave #Hint := _root_.Perennial.net.http.internal.internalInit_access $$ H_net_http_internal
    iunfold _root_.Perennial.net.http.internal.internalInit at Hint
    iunfold EtcdGrove.errorsNewVar at Hint
    icases Hint with ⟨⟨%xBNA, #HiBNA, -⟩, ⟨%xAH, #HiAH, -⟩⟩
    try wp_auto
    wp_apply time.wp_Unix as %tm -
    try wp_auto
    wp_call
    try wp_auto
    wp_apply errors.wp_New_errorString as %xHj ⟨#_, #_⟩
    try wp_auto
    wp_apply errors.wp_New_errorString as %xCL ⟨#_, #_⟩
    try wp_auto
    wp_apply wp_string_to_bytes _ as %scrlf ⟨Scrlf, -⟩
    try wp_auto
    wp_apply errors.wp_New_errorString as %xTL ⟨#STL, #MTL⟩
    try wp_auto
    wp_apply errors.wp_New_errorString as %xSC ⟨#_, #_⟩
    try wp_auto
    wp_apply (wp_map_make1 (K := GoString) (V := w64) go.string go.int) as %mU HmU
    try wp_auto
    wp_apply errors.wp_New_errorString as %xMT ⟨#_, #_⟩
    try wp_auto
    wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string go.bool) as %mX HmX
    try wp_auto
    wp_apply (wp_mapInsert (K := GoString) (V := Bool) go.string) $$ HmX as HmX
    try wp_auto
    wp_apply (wp_mapInsert (K := GoString) (V := Bool) go.string) $$ HmX as HmX
    try wp_auto
    wp_apply errors.wp_New_errorString as %xRC ⟨#_, #_⟩
    try wp_auto
    -- the trusted `init.«0»`: does nothing (`Net/TrustedCode/net/http.lean`)
    wp_func_call
    wp_call
    try wp_auto
    -- the trusted `init.«1»`: may set `use121` when the setting is `"1"`
    wp_func_call
    wp_apply wp_init_1 $$ Huse121 as ⟨%b121, Huse121, %Hb121⟩
    ipersist HNoBody
    ipersist HmaxSlice
    ipersist HtestHookServerServe
    ipersist HDefaultServeMux
    ipersist HServerContextKey
    ipersist HLocalAddrContextKey
    ipersist HaLongTimeAgo
    ipersist Huse121
    ipersist HerrTooLarge
    ihave #Htok := vendor.golang_org.x.net.http.httpguts.tokenTable_access $$ H_vendor_golang_org_x_net_http_httpguts
    iframe Hown
    isplitl [HdefaultServeMux Hw2k Hw4k Hrp]
    · iapply hR
      iunfold initRaw
      iframe HdefaultServeMux Hw2k Hw4k Hrp HmaxSlice HtestHookServerServe HDefaultServeMux
      isplitr
      · iexists b121
        iframe Huse121
        ipureintro
        exact Hb121
      isplitr
      · iexists _, _
        iframe HServerContextKey HLocalAddrContextKey
      iexists _
      iexact HaLongTimeAgo
    isplitr
    · ipureintro
      exact isPanic_intoVal _
    is_pkg_init_finish
    imodintro
    imodintro
    iunfold httpEnv
    iframe #
    isplitl []
    · iunfold errors.newVar
      iexists xTL
      iframe HerrTooLarge STL MTL
    iexists (zero_val net.http.noBody)
    itrivial
  · iintro ⟨Hown, #Hpk, Hres⟩
    iapply HΦ
    iframe Hown Hres
    iexact Hpk

/-- **net/http's `wp_initialize'`** (Perennial's form: net/http initialized or not), from
`wp_init_gen`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.net.http get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗ isPkgInit (PROP := IProp GF) pkg_id.net.http }} := by
  iintro %Φ Hown HΦ
  iapply (wp_init_gen get_is_pkg_init get_is_pkg_init iprop(True)
    (by rw [Hinit.1]; iintro ⟨Hown, #H⟩; iframe Hown H) (by iintro -; imodintro; ipureintro; trivial)
    (fun _ => .rfl) Hinit) $$ Hown
  iintro !> ⟨Hown, #Hpk, -⟩
  iapply HΦ
  iframe Hown Hpk

end init

end net.http
end Perennial
