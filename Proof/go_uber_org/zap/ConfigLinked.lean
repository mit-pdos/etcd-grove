/-
`zap.Config.Build` of a JSON configuration writing to `"stderr"`, linked (p2-su-zap, 2026-12-24). Four things are left as
hypotheses: `strings.LastIndexByte`'s spec (`url.URL.Port`'s callee; Perennial does not translate it), what the sink
`"stderr"` opens does (`zap.stderrSinkLaw`), `ioCore.Write`'s spec (names only), and that zap's JSON encoder encodes
(`zapcore.jsonEncoder.EncodeEntry.law`, names only).
-/
module

public import Proof.go_uber_org.zap.BuildOk
public import Proof.go_uber_org.zap.Config__buildEncoder
public import Proof.go_uber_org.zap.Config__openSinks
public import Proof.go_uber_org.zap.newEncoder
public import Proof.go_uber_org.zap.Open
public import Proof.go_uber_org.zap.open
public import Proof.go_uber_org.zap.CombineWriteSyncers
public import Proof.go_uber_org.zap.sinkRegistry__newSink
public import Proof.go_uber_org.zap.sinkRegistry__newFileSinkFromURL
public import Proof.go_uber_org.zap.sinkRegistry__newFileSinkFromPath
public import Proof.go_uber_org.zap.zapcore.Lock
public import Proof.go_uber_org.zap.zapcore.NewMultiWriteSyncer
public import Proof.go_uber_org.zap.zapcore.IoCoreOk
public import Proof.go_uber_org.zap.zapcore.SamplerOk
public import Proof.go_uber_org.zap.internal.pool.Pool__Get
public import Proof.net.url.Results
public import Proof.net.url.splitHostPort
public import Proof.net.url.URL__Port
public import Proof.net.url.URL__Hostname
public import Proof.path.filepath.IsAbs
public import Proof.internal.filepathlite.IsAbs
public import Perennial.Proof.internal.stringslite.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

/-- `buildEncoder` of a JSON configuration (closed). -/
theorem zap.Config.wp_buildEncoder : zap.Config.buildEncoder.specJSON (GF := GF) (hG := hG) :=
  zap.Config.buildEncoder.wp_proofJSON zap.newEncoder.wp_proofJSON

/-- `openSinks` of `"stderr"`, given `strings.LastIndexByte` and the `"stderr"` sink. -/
theorem zap.Config.wp_openSinks
    (hLast : strings.LastIndexByte.spec (GF := GF) (hG := hG))
    (sink : zap.stderrSinkLaw (GF := GF) (hG := hG)) :
    zap.Config.openSinks.specStderr (GF := GF) (hG := hG) :=
  have hSplit := _root_.Perennial.net.url.splitHostPort.wp_proof (GF := GF) (hG := hG) hLast
    _root_.Perennial.net.url.validOptionalPort.wp _root_.Perennial.strings.wp_HasPrefix
    _root_.Perennial.strings.wp_HasSuffix
  have hURL := zap.sinkRegistry.newFileSinkFromURL.wp_proofStderr (GF := GF) (hG := hG)
    zap.sinkRegistry.newFileSinkFromPath.wp_proofStderr
    (_root_.Perennial.net.url.URL.Port.wp_proof hSplit) (_root_.Perennial.net.url.URL.Hostname.wp_proof hSplit)
  zap.Config.openSinks.wp_proofStderr
    (zap.Open.wp_proofStderr
      (zap.open.wp_proofStderr
        (zap.sinkRegistry.newSink.wp_proofStderr _root_.Perennial.net.url.Parse.wp
          (filepath.IsAbs.wp_proof (filepathlite.IsAbs.wp_proof
            _root_.Perennial.internal.stringslite.wp_HasPrefix)) hURL))
      (zap.CombineWriteSyncers.wp_proofOne zapcore.Lock.wp_proof zapcore.NewMultiWriteSyncer.wp_proofOne))
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock sink

/-- `Config.Build` of etcd's kind of configuration, given those two, the core's `Write` and the encoder. -/
theorem zap.Config.wp_Build
    (hLast : strings.LastIndexByte.spec (GF := GF) (hG := hG))
    (sink : zap.stderrSinkLaw (GF := GF) (hG := hG))
    (wp_Write : zapcore.ioCore.Write.spec (GF := GF) (hG := hG))
    (encodes : zapcore.jsonEncoder.EncodeEntry.law (GF := GF) (hG := hG)) :
    zap.Config.Build.specJSON (GF := GF) (hG := hG) :=
  zap.Config.Build.wp_proofJSON
    (zapcore.NewCore.wp_proofOk zap.internal.pool.Pool.Get.wp_proof wp_Write)
    sync.atomic.Int32.wp_Load
    (zapcore.NewSamplerWithOptions.wp_proofOk sync.atomic.Int64.wp_Load sync.atomic.Int64.wp_CompareAndSwap
      sync.atomic.Uint64.wp_Add sync.atomic.Uint64.wp_Store time.Time.wp_UnixNano time.Duration.wp_Nanoseconds)
    zap.Config.wp_buildEncoder (zap.Config.wp_openSinks hLast sink) encodes

end link

end EtcdGrove
end Perennial
