/- The package-initialization instance of `github.com/gorilla/websocket` (fact `True`: its variables: nothing translated reads them;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.github_com.gorilla.websocket
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.context.Base
public import Proof.crypto.tls.PkgInit
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Proof.io.ioutil.Base
public import Net.Proof.net.Base
public import Proof.net.http.Base
public import Proof.net.http.httptrace.Base
public import Proof.net.url.PkgInit
public import Perennial.Proof.strings.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.sync.Base
public import Proof.bufio.PkgInit
public import Perennial.Proof.encoding.binary.Base
public import Perennial.Proof.math.rand.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.unicode.utf8.Base
public import Proof.encoding.json.Base
public import Perennial.Proof.unsafe.Base
public import Proof.encoding.base64.Base
public import Perennial.Proof.crypto.rand.Base
public import Perennial.Proof.crypto.sha1.Base
public import Proof.os.PkgInit
public import Proof.compress.flate.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace github_com.gorilla.websocket
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.gorilla.websocket :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.gorilla.websocket :=
  build_get_is_pkg_init_wf

end github_com.gorilla.websocket
end Perennial
