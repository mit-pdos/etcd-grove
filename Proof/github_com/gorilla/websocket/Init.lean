/-
Package initialization of `github_com.gorilla.websocket`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers (eight `errors.New`
errors; the pointers `DefaultDialer`, `errWriteTimeout`, `errUnexpectedEOF` (which calls `io.ErrUnexpectedEOF.Error()`)
and the proxy's two; `validReceivedCloseCodes`' map literal; `keyGUID`; `isTokenOctet`'s array literal;
`proxy_socks5Errors`), then its translated `init()` (`proxy.go`: `proxy_RegisterDialerType("http", f)`, which makes the
map of proxy dialers and stores `f`, not called). `flateReaderPool`, a `sync.Pool` whose `New` is a function literal,
stores the function without calling it.
-/
module

public import Proof.github_com.gorilla.websocket.Base
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.context.Link
public import Perennial.Proof.crypto.rand.Link
public import Perennial.Proof.crypto.sha1.Link
public import Perennial.Proof.encoding.binary.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.math.rand.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Perennial.Proof.unicode.utf8.Link
public import Perennial.Proof.unsafe.Link
public import Proof.bufio.Init
public import Proof.compress.flate.Init
public import Proof.crypto.tls.Init
public import Proof.encoding.base64.Init
public import Proof.encoding.json.Init
public import Proof.io.ioutil.Init
public import Proof.net.Init
public import Proof.net.http.Init
public import Proof.net.http.httptrace.Init
public import Proof.net.url.Init
public import Proof.os.Init
public import Perennial.Proof.errors.NewVar

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

end Perennial
