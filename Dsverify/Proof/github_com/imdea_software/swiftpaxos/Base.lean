/-
The swiftpaxos kit's common base (notes/dsv-swiftpaxos.md), in place of the lab's generated
`SwiftNetSpec.lean` (dsverify-lab examples/swiftpaxos/proof, run swift-n2nofast-1) and its
`Harness/SafeDistSha.lean`:

* the extension list of the kit's machines, `netShaExts`, and their ghost state `netDistGF`
  (`Exts.lean`, imported): this repository's net extension (`Net.netExt`) and Perennial's SHA-256
  extension with `sha256NoCollisionFilter`, under the lab's names (namespace `Dsv`), so the lab's
  files keep their `attribute [local instance] netShaExts ...` lines. (`Net/Statement`'s bridge is
  for `[netExt]` alone: `notes/dsv-swiftpaxos.md`, "Design findings".)
* `SwiftNetPkgState`: the libraries' representation hypotheses (`SwiftLibs`). The packages'
  post-initialization facts are their `Base.lean` instances, imported here (the lab's
  `SwiftNetPkgState` held them as a run-level choice).
-/
module

public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.Exts
public import Perennial.GooseLang.Ext.Reflect.Specs
public import Dsverify.GeneratedProof.github_com.imdea_software.swiftpaxos.examples.swiftnet
public import GooseLang.Ext.Net.Adequacy
public import GooseLang.Ext.Net.Proto
public import Perennial.GooseLang.Ext.Sha256.Specs
public import Perennial.Proof.crypto.sha256
public import Dsverify.GeneratedProof.github_com.emirpasic.gods.utils
public import Dsverify.GeneratedProof.github_com.google.uuid
public import Dsverify.GeneratedProof.os.signal
public import Net.Proof.net.Base
public import Dsverify.Spec.github_com.imdea_software.swiftpaxos.swift.Wire
public import Dsverify.Proof.github_com.emirpasic.gods.maps.treemap.Defs
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Base
public import Proof.net.url.PkgInit
public import Proof.os.PkgInit
public import Proof.bufio.PkgInit
public import Proof.syscall.PkgInit
public import Proof.math.rand.Base
public import Dsverify.Proof.github_com.emirpasic.gods.utils.Base
public import Dsverify.Proof.github_com.emirpasic.gods.containers.Base
public import Dsverify.Proof.github_com.emirpasic.gods.maps.Base
public import Dsverify.Proof.github_com.emirpasic.gods.trees.Base
public import Dsverify.Proof.github_com.emirpasic.gods.trees.redblacktree.Base
public import Dsverify.Proof.github_com.emirpasic.gods.maps.treemap.Base
public import Proof.encoding.json.Base
public import Dsverify.Proof.encoding.gob.Init
public import Dsverify.Proof.github_com.google.uuid.Init
public import Dsverify.Proof.os.signal.Init
public import Net.Proof.net.rpc.PkgInit
public import Net.Proof.net.http.PkgInit
public import Dsverify.Proof.github_com.orcaman.concurrent_map.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.rpc.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.dlog.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.config.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.state.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.hook.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.replica.defs.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.replica.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.client.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.swift.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.master.Base
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Base
public import Proof.unicode.utf8.Base
public import Proof.internal.poll.PkgInit
public import Perennial.Proof.log
public import Perennial.Proof.sync
public import Perennial.Proof.time
public import Perennial.Proof.io
public import Perennial.Proof.bytes
public import Perennial.Proof.context
public import Perennial.Proof.reflect
public import Perennial.Proof.slices
public import Perennial.Proof.strings
public import Perennial.Proof.fmt
public import Perennial.Proof.errors
public import Perennial.Proof.strconv
public import Perennial.Proof.sort
public import Perennial.Proof.math
public import Perennial.Proof.encoding.binary
public import Perennial.Proof.runtime
public import Perennial.Proof.math.bits

@[expose] public section

noncomputable section

namespace Perennial

namespace net.rpc

open Iris Iris.BI

/-- The kit's codec, as the specs see it (the lab's `RpcCodec`; `lib/NetRpc.lean`). -/
class RpcCodec [GooseExts] (GF : BundledGFunctors) where
  enc : GoInterface → (List w8 → IProp GF) → IProp GF
  dec : List w8 → GoInterface → (Bool → IProp GF) → IProp GF
  call : GoInterface → GoString → List w8 → (List w8 → GoString → Bool → IProp GF) → IProp GF
  methods : GoInterface → IProp GF
  /-- the receivers' representations (`Net/`'s `CodecSpec.rcv`, the net/rpc server's) -/
  rcv : GoInterface → (Loc → IProp GF) → IProp GF

end net.rpc

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net Dsv

namespace github_com.imdea_software.swiftpaxos

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_hasReflect
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256

section defs
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **The libraries' representation predicates, hypotheses** (notes/dsv-swiftpaxos.md,
"Hypotheses"): the predicates the specs of the libraries without a proved model here are stated
over, with the laws the proof uses of them, each named after the lab's definition or lemma (the
lab proved them over its own models). A deployment's proof is given them, with their specs
(`SwiftHyps`), and proves `swiftpaxos_remote_robust` for any choice. -/
class SwiftLibs (GF : BundledGFunctors) extends Net.NetProtoGS where
  /-- The real `encoding/gob`'s format (Spec/swift/Wire.lean, `sp.GobFmt`): the instance
  `swiftGobFmt` below. -/
  gobFmt : sp.GobFmt
  /-- A fresh `*gob.Encoder` at `enc` writing to `w` (Spec/encoding/gob/Defs.lean; the lab's
  model's `enc ↦ Encoder{w}`). The format it writes is the parent `sp.GobFmt`'s. -/
  gobEncoder : HeapGS HasLC.hasLC GF → Loc → GoInterface → IProp GF
  /-- A fresh `*gob.Decoder` at `dec` reading `r` directly (the lab's model's `dec ↦ Decoder{r}`). -/
  gobDecoder : HeapGS HasLC.hasLC GF → Loc → GoInterface → IProp GF

/-- gob's format from the libraries at the deployment's ghost state: an instance with `GF` fixed
(an instance through a parent projection would leave `GF` undetermined, which instance search
does not solve). -/
instance swiftGobFmt [l : SwiftLibs Dsv.netDistGF] : sp.GobFmt := l.gobFmt

/-- The lab's `SwiftNetPkgState`, here only the libraries' representation hypotheses (`SwiftLibs`):
each package's post-initialization fact is its own `IsPkgInit` instance, in its `Base.lean`
(`Dsverify/Proof/<package>/Base.lean`, imported above; the lab's run-level choice `pkgStates` gave
them as fields). Kept as a class so the ported proofs' `[SwiftNetPkgState GF]` binders stand. -/
class SwiftNetPkgState (GF : BundledGFunctors) extends SwiftLibs GF

/-- A choice of `SwiftNetPkgState` at every heap. -/
abbrev SwiftNetPkgStates [GoGlobalContext] :=
  ∀ {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics], SwiftNetPkgState GF

end defs

end github_com.imdea_software.swiftpaxos

end Perennial
