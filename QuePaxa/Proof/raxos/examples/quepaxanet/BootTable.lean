/- Lean-first (no Rocq counterpart).

# quepaxa: the package facts of its machines' first initialization

The tables of a machine's boot (written by `etc/gen-driver-boottable.py` from `quepaxanet`'s
`PkgTable.lean`: every machine runs `quepaxanet`'s initialization, then its entry point): generic in
a program's table `G` that gives every package of `quepaxanet`'s import closure its `isPkgInit`
(`BootG G`), the facts at `G` (`wf_*`) and, for the packages whose closure avoids the owned packages
(`ownedPkgs`: `quepaxanet` alone: every other package's first initialization is its `wp_initialize'`
(the machine's package state, `ownGoState`, handed to the entry point after it)), at `gOff S G` for
`S` a sub-list of `ownedPkgs` (`wfO_*`): the table in which the packages of `S` are not initialized
yet.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.PkgTable

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

namespace raxos.examples.quepaxanet

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section table
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- The table `G` with the packages of `S` not initialized (their entry `False`). -/
def gOff (S : List GoString) (G : GoString → IProp GF) : GoString → IProp GF := fun p =>
  if p ∈ S then iprop(False) else G p

theorem gOff_ne (S : List GoString) (G : GoString → IProp GF) (p : GoString) (h : p ∉ S) :
    gOff S G p = G p := by
  unfold gOff; rw [if_neg h]

theorem gOff_off (S : List GoString) (G : GoString → IProp GF) (p : GoString) (h : p ∈ S) :
    gOff S G p ⊢ iprop(False) := by
  unfold gOff; rw [if_pos h]

theorem gOff_sub (S S' : List GoString) (G : GoString → IProp GF) (h : ∀ q ∈ S', q ∈ S)
    (p : GoString) : gOff S G p ⊢ gOff S' G p := by
  unfold gOff
  by_cases h' : p ∈ S'
  · rw [if_pos (h p h'), if_pos h']
  · rw [if_neg h']
    split
    · exact false_elim
    · exact .rfl

theorem gOff_nil (G : GoString → IProp GF) : gOff [] G = G := by
  funext p; unfold gOff; simp

theorem gOff_le (S : List GoString) (G : GoString → IProp GF) (p : GoString) :
    gOff S G p ⊢ G p := by
  unfold gOff
  split
  · exact false_elim
  · exact .rfl

/-- The owned packages (the file header). -/
def ownedPkgs : List GoString :=
  [pkg_id.raxos.examples.quepaxanet]

/-- A program's table gives every package of `quepaxanet`'s import closure its fact. -/
structure BootG (G : GoString → IProp GF) : Prop where
  e_unsafe : G pkg_id.«unsafe» = isPkgInit (PROP := IProp GF) pkg_id.«unsafe»
  e_internal_gomodel : G pkg_id.internal.gomodel = isPkgInit (PROP := IProp GF) pkg_id.internal.gomodel
  e_internal_bytealg : G pkg_id.internal.bytealg = isPkgInit (PROP := IProp GF) pkg_id.internal.bytealg
  e_unicode_utf8 : G pkg_id.unicode.utf8 = isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8
  e_internal_stringslite : G pkg_id.internal.stringslite = isPkgInit (PROP := IProp GF) pkg_id.internal.stringslite
  e_unicode : G pkg_id.unicode = isPkgInit (PROP := IProp GF) pkg_id.unicode
  e_internal_abi : G pkg_id.internal.abi = isPkgInit (PROP := IProp GF) pkg_id.internal.abi
  e_internal_reflectcore : G pkg_id.internal.reflectcore = isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore
  e_internal_reflectlite : G pkg_id.internal.reflectlite = isPkgInit (PROP := IProp GF) pkg_id.internal.reflectlite
  e_errors : G pkg_id.errors = isPkgInit (PROP := IProp GF) pkg_id.errors
  e_sync_atomic : G pkg_id.sync.atomic = isPkgInit (PROP := IProp GF) pkg_id.sync.atomic
  e_internal_race : G pkg_id.internal.race = isPkgInit (PROP := IProp GF) pkg_id.internal.race
  e_internal_sync : G pkg_id.internal.sync = isPkgInit (PROP := IProp GF) pkg_id.internal.sync
  e_internal_synctest : G pkg_id.internal.synctest = isPkgInit (PROP := IProp GF) pkg_id.internal.synctest
  e_sync : G pkg_id.sync = isPkgInit (PROP := IProp GF) pkg_id.sync
  e_io : G pkg_id.io = isPkgInit (PROP := IProp GF) pkg_id.io
  e_strings : G pkg_id.strings = isPkgInit (PROP := IProp GF) pkg_id.strings
  e_github_com_mit_pdos_etcd_grove_examples_lib_scw : G pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw = isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw
  e_time : G pkg_id.time = isPkgInit (PROP := IProp GF) pkg_id.time
  e_context : G pkg_id.context = isPkgInit (PROP := IProp GF) pkg_id.context
  e_math_bits : G pkg_id.math.bits = isPkgInit (PROP := IProp GF) pkg_id.math.bits
  e_cmp : G pkg_id.cmp = isPkgInit (PROP := IProp GF) pkg_id.cmp
  e_iter : G pkg_id.iter = isPkgInit (PROP := IProp GF) pkg_id.iter
  e_slices : G pkg_id.slices = isPkgInit (PROP := IProp GF) pkg_id.slices
  e_sort : G pkg_id.sort = isPkgInit (PROP := IProp GF) pkg_id.sort
  e_internal_strconv : G pkg_id.internal.strconv = isPkgInit (PROP := IProp GF) pkg_id.internal.strconv
  e_strconv : G pkg_id.strconv = isPkgInit (PROP := IProp GF) pkg_id.strconv
  e_reflect : G pkg_id.reflect = isPkgInit (PROP := IProp GF) pkg_id.reflect
  e_internal_fmtsort : G pkg_id.internal.fmtsort = isPkgInit (PROP := IProp GF) pkg_id.internal.fmtsort
  e_fmt : G pkg_id.fmt = isPkgInit (PROP := IProp GF) pkg_id.fmt
  e_github_com_anishathalye_porcupine : G pkg_id.github_com.anishathalye.porcupine = isPkgInit (PROP := IProp GF) pkg_id.github_com.anishathalye.porcupine
  e_internal_byteorder : G pkg_id.internal.byteorder = isPkgInit (PROP := IProp GF) pkg_id.internal.byteorder
  e_unique : G pkg_id.unique = isPkgInit (PROP := IProp GF) pkg_id.unique
  e_net_netip : G pkg_id.net.netip = isPkgInit (PROP := IProp GF) pkg_id.net.netip
  e_internal_filepathlite : G pkg_id.internal.filepathlite = isPkgInit (PROP := IProp GF) pkg_id.internal.filepathlite
  e_internal_oserror : G pkg_id.internal.oserror = isPkgInit (PROP := IProp GF) pkg_id.internal.oserror
  e_io_fs : G pkg_id.io.fs = isPkgInit (PROP := IProp GF) pkg_id.io.fs
  e_syscall : G pkg_id.syscall = isPkgInit (PROP := IProp GF) pkg_id.syscall
  e_internal_testlog : G pkg_id.internal.testlog = isPkgInit (PROP := IProp GF) pkg_id.internal.testlog
  e_internal_syscall_unix : G pkg_id.internal.syscall.unix = isPkgInit (PROP := IProp GF) pkg_id.internal.syscall.unix
  e_internal_poll : G pkg_id.internal.poll = isPkgInit (PROP := IProp GF) pkg_id.internal.poll
  e_os : G pkg_id.os = isPkgInit (PROP := IProp GF) pkg_id.os
  e_net : G pkg_id.net = isPkgInit (PROP := IProp GF) pkg_id.net
  e_github_com_goose_lang_primitive : G pkg_id.github_com.goose_lang.primitive = isPkgInit (PROP := IProp GF) pkg_id.github_com.goose_lang.primitive
  e_github_com_mit_pdos_etcd_grove_examples_lib_lintest : G pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest = isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest
  e_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient : G pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient = isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient
  e_github_com_mit_pdos_etcd_grove_examples_lib_remote : G pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote = isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote
  e_bytes : G pkg_id.bytes = isPkgInit (PROP := IProp GF) pkg_id.bytes
  e_bufio : G pkg_id.bufio = isPkgInit (PROP := IProp GF) pkg_id.bufio
  e_math : G pkg_id.math = isPkgInit (PROP := IProp GF) pkg_id.math
  e_encoding_binary : G pkg_id.encoding.binary = isPkgInit (PROP := IProp GF) pkg_id.encoding.binary
  e_log : G pkg_id.log = isPkgInit (PROP := IProp GF) pkg_id.log
  e_math_rand : G pkg_id.math.rand = isPkgInit (PROP := IProp GF) pkg_id.math.rand
  e_gopkg_in_yaml_v2 : G pkg_id.gopkg_in.yaml_v2 = isPkgInit (PROP := IProp GF) pkg_id.gopkg_in.yaml_v2
  e_io_ioutil : G pkg_id.io.ioutil = isPkgInit (PROP := IProp GF) pkg_id.io.ioutil
  e_raxos_configuration : G pkg_id.raxos.configuration = isPkgInit (PROP := IProp GF) pkg_id.raxos.configuration
  e_google_golang_org_protobuf_reflect_protoreflect : G pkg_id.google_golang_org.protobuf.reflect.protoreflect = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.reflect.protoreflect
  e_google_golang_org_protobuf_internal_pragma : G pkg_id.google_golang_org.protobuf.internal.pragma = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.internal.pragma
  e_google_golang_org_protobuf_encoding_prototext : G pkg_id.google_golang_org.protobuf.encoding.prototext = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.encoding.prototext
  e_google_golang_org_protobuf_internal_impl : G pkg_id.google_golang_org.protobuf.internal.impl = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.internal.impl
  e_google_golang_org_protobuf_runtime_protoimpl : G pkg_id.google_golang_org.protobuf.runtime.protoimpl = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoimpl
  e_google_golang_org_protobuf_encoding_protowire : G pkg_id.google_golang_org.protobuf.encoding.protowire = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.encoding.protowire
  e_google_golang_org_protobuf_proto : G pkg_id.google_golang_org.protobuf.proto = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto
  e_raxos_proto : G pkg_id.raxos.proto = isPkgInit (PROP := IProp GF) pkg_id.raxos.proto
  e_models_lab_pbcodec : G pkg_id.models_lab.pbcodec = isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbcodec
  e_raxos_proto_client : G pkg_id.raxos.proto.client = isPkgInit (PROP := IProp GF) pkg_id.raxos.proto.client
  e_google_golang_org_grpc_backoff : G pkg_id.google_golang_org.grpc.backoff = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.backoff
  e_google_golang_org_grpc_grpclog_internal : G pkg_id.google_golang_org.grpc.grpclog.internal = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog.internal
  e_google_golang_org_grpc_grpclog : G pkg_id.google_golang_org.grpc.grpclog = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog
  e_google_golang_org_grpc_connectivity : G pkg_id.google_golang_org.grpc.connectivity = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.connectivity
  e_google_golang_org_grpc_internal : G pkg_id.google_golang_org.grpc.internal = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal
  e_google_golang_org_grpc_codes : G pkg_id.google_golang_org.grpc.codes = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.codes
  e_google_golang_org_protobuf_types_known_anypb : G pkg_id.google_golang_org.protobuf.types.known.anypb = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.types.known.anypb
  e_google_golang_org_genproto_googleapis_rpc_status : G pkg_id.google_golang_org.genproto.googleapis.rpc.status = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.genproto.googleapis.rpc.status
  e_google_golang_org_grpc_internal_status : G pkg_id.google_golang_org.grpc.internal.status = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.status
  e_google_golang_org_grpc_status : G pkg_id.google_golang_org.grpc.status = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status
  e_internal_godebug : G pkg_id.internal.godebug = isPkgInit (PROP := IProp GF) pkg_id.internal.godebug
  e_net_url : G pkg_id.net.url = isPkgInit (PROP := IProp GF) pkg_id.net.url
  e_google_golang_org_grpc_keepalive : G pkg_id.google_golang_org.grpc.keepalive = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.keepalive
  e_maps : G pkg_id.maps = isPkgInit (PROP := IProp GF) pkg_id.maps
  e_google_golang_org_grpc_attributes : G pkg_id.google_golang_org.grpc.attributes = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.attributes
  e_google_golang_org_grpc_credentials : G pkg_id.google_golang_org.grpc.credentials = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.credentials
  e_google_golang_org_grpc_metadata : G pkg_id.google_golang_org.grpc.metadata = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata
  e_google_golang_org_grpc_stats : G pkg_id.google_golang_org.grpc.stats = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.stats
  e_google_golang_org_grpc_experimental_stats : G pkg_id.google_golang_org.grpc.experimental.stats = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.experimental.stats
  e_google_golang_org_grpc_serviceconfig : G pkg_id.google_golang_org.grpc.serviceconfig = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.serviceconfig
  e_google_golang_org_grpc_resolver : G pkg_id.google_golang_org.grpc.resolver = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver
  e_google_golang_org_grpc_internal_resolver_passthrough : G pkg_id.google_golang_org.grpc.internal.resolver.passthrough = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.resolver.passthrough
  e_google_golang_org_grpc_internal_resolver_unix : G pkg_id.google_golang_org.grpc.internal.resolver.unix = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.resolver.unix
  e_google_golang_org_grpc_resolver_dns : G pkg_id.google_golang_org.grpc.resolver.dns = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver.dns
  e_google_golang_org_grpc_encoding_internal : G pkg_id.google_golang_org.grpc.encoding.internal = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.encoding.internal
  e_google_golang_org_grpc_internal_grpcutil : G pkg_id.google_golang_org.grpc.internal.grpcutil = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.grpcutil
  e_google_golang_org_grpc_internal_mem : G pkg_id.google_golang_org.grpc.internal.mem = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.mem
  e_google_golang_org_grpc_mem : G pkg_id.google_golang_org.grpc.mem = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.mem
  e_google_golang_org_grpc_encoding : G pkg_id.google_golang_org.grpc.encoding = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.encoding
  e_google_golang_org_protobuf_runtime_protoiface : G pkg_id.google_golang_org.protobuf.runtime.protoiface = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoiface
  e_google_golang_org_protobuf_protoadapt : G pkg_id.google_golang_org.protobuf.protoadapt = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.protoadapt
  e_google_golang_org_grpc_encoding_proto : G pkg_id.google_golang_org.grpc.encoding.proto = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.encoding.proto
  e_google_golang_org_grpc_channelz : G pkg_id.google_golang_org.grpc.channelz = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.channelz
  e_google_golang_org_grpc_credentials_insecure : G pkg_id.google_golang_org.grpc.credentials.insecure = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.credentials.insecure
  e_google_golang_org_grpc_internal_backoff : G pkg_id.google_golang_org.grpc.internal.backoff = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.backoff
  e_regexp : G pkg_id.regexp = isPkgInit (PROP := IProp GF) pkg_id.regexp
  e_google_golang_org_grpc_internal_binarylog : G pkg_id.google_golang_org.grpc.internal.binarylog = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.binarylog
  e_google_golang_org_grpc_internal_transport_networktype : G pkg_id.google_golang_org.grpc.internal.transport.networktype = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.transport.networktype
  e_encoding_base64 : G pkg_id.encoding.base64 = isPkgInit (PROP := IProp GF) pkg_id.encoding.base64
  e_google_golang_org_grpc_internal_metadata : G pkg_id.google_golang_org.grpc.internal.metadata = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.metadata
  e_google_golang_org_grpc_peer : G pkg_id.google_golang_org.grpc.peer = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.peer
  e_compress_gzip : G pkg_id.compress.gzip = isPkgInit (PROP := IProp GF) pkg_id.compress.gzip
  e_google_golang_org_grpc_internal_buffer : G pkg_id.google_golang_org.grpc.internal.buffer = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.buffer
  e_google_golang_org_grpc_internal_grpcsync : G pkg_id.google_golang_org.grpc.internal.grpcsync = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.grpcsync
  e_google_golang_org_grpc_internal_stats : G pkg_id.google_golang_org.grpc.internal.stats = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.stats
  e_google_golang_org_grpc_tap : G pkg_id.google_golang_org.grpc.tap = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.tap
  e_google_golang_org_grpc_internal_serviceconfig : G pkg_id.google_golang_org.grpc.internal.serviceconfig = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.serviceconfig
  e_google_golang_org_grpc : G pkg_id.google_golang_org.grpc = isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc
  e_github_com_go_redis_redis_v8 : G pkg_id.github_com.go_redis.redis.v8 = isPkgInit (PROP := IProp GF) pkg_id.github_com.go_redis.redis.v8
  e_encoding_gob : G pkg_id.encoding.gob = isPkgInit (PROP := IProp GF) pkg_id.encoding.gob
  e_raxos_common : G pkg_id.raxos.common = isPkgInit (PROP := IProp GF) pkg_id.raxos.common
  e_raxos_replica_src : G pkg_id.raxos.replica.src = isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src
  e_raxos_examples_quepaxanet : G pkg_id.raxos.examples.quepaxanet = isPkgInit (PROP := IProp GF) pkg_id.raxos.examples.quepaxanet

theorem wf_unsafe {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.«unsafe» G :=
  And.intro h.e_unsafe True.intro

theorem wf_internal_gomodel {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.gomodel G :=
  And.intro h.e_internal_gomodel ⟨wf_unsafe h, True.intro⟩

theorem wf_internal_bytealg {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.bytealg G :=
  And.intro h.e_internal_bytealg ⟨wf_internal_gomodel h, True.intro⟩

theorem wf_unicode_utf8 {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.unicode.utf8 G :=
  And.intro h.e_unicode_utf8 True.intro

theorem wf_internal_stringslite {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.stringslite G :=
  And.intro h.e_internal_stringslite ⟨wf_internal_bytealg h, True.intro⟩

theorem wf_unicode {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.unicode G :=
  And.intro h.e_unicode True.intro

theorem wf_internal_abi {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.abi G :=
  And.intro h.e_internal_abi True.intro

theorem wf_internal_reflectcore {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.reflectcore G :=
  And.intro h.e_internal_reflectcore True.intro

theorem wf_internal_reflectlite {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.reflectlite G :=
  And.intro h.e_internal_reflectlite ⟨wf_internal_abi h, wf_internal_gomodel h, wf_internal_reflectcore h, True.intro⟩

theorem wf_errors {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.errors G :=
  And.intro h.e_errors ⟨wf_internal_reflectlite h, True.intro⟩

theorem wf_sync_atomic {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.sync.atomic G :=
  And.intro h.e_sync_atomic True.intro

theorem wf_internal_race {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.race G :=
  And.intro h.e_internal_race ⟨wf_unsafe h, True.intro⟩

theorem wf_internal_sync {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.sync G :=
  And.intro h.e_internal_sync ⟨wf_sync_atomic h, wf_unsafe h, wf_internal_race h, wf_internal_gomodel h, True.intro⟩

theorem wf_internal_synctest {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.synctest G :=
  And.intro h.e_internal_synctest True.intro

theorem wf_sync {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.sync G :=
  And.intro h.e_sync ⟨wf_sync_atomic h, wf_internal_gomodel h, wf_internal_sync h, wf_internal_race h, wf_internal_synctest h, True.intro⟩

theorem wf_io {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.io G :=
  And.intro h.e_io ⟨wf_errors h, wf_sync h, True.intro⟩

theorem wf_strings {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.strings G :=
  And.intro h.e_strings ⟨wf_internal_gomodel h, wf_internal_bytealg h, wf_unicode_utf8 h, wf_internal_stringslite h, wf_unicode h, wf_io h, wf_sync h, True.intro⟩

theorem wf_github_com_mit_pdos_etcd_grove_examples_lib_scw {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw G :=
  And.intro h.e_github_com_mit_pdos_etcd_grove_examples_lib_scw True.intro

theorem wf_time {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.time G :=
  And.intro h.e_time ⟨wf_errors h, wf_internal_gomodel h, wf_sync_atomic h, True.intro⟩

theorem wf_context {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.context G :=
  And.intro h.e_context ⟨wf_errors h, wf_internal_reflectlite h, wf_sync h, wf_sync_atomic h, wf_time h, True.intro⟩

theorem wf_math_bits {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.math.bits G :=
  And.intro h.e_math_bits ⟨wf_unsafe h, True.intro⟩

theorem wf_cmp {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.cmp G :=
  And.intro h.e_cmp True.intro

theorem wf_iter {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.iter G :=
  And.intro h.e_iter True.intro

theorem wf_slices {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.slices G :=
  And.intro h.e_slices ⟨wf_cmp h, wf_iter h, wf_math_bits h, True.intro⟩

theorem wf_sort {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.sort G :=
  And.intro h.e_sort ⟨wf_internal_reflectlite h, wf_math_bits h, wf_slices h, True.intro⟩

theorem wf_internal_strconv {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.strconv G :=
  And.intro h.e_internal_strconv ⟨wf_math_bits h, True.intro⟩

theorem wf_strconv {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.strconv G :=
  And.intro h.e_strconv ⟨wf_errors h, wf_internal_strconv h, wf_internal_stringslite h, wf_unicode_utf8 h, True.intro⟩

theorem wf_reflect {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.reflect G :=
  And.intro h.e_reflect ⟨wf_internal_gomodel h, wf_internal_reflectcore h, wf_unsafe h, wf_iter h, wf_strconv h, True.intro⟩

theorem wf_internal_fmtsort {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.fmtsort G :=
  And.intro h.e_internal_fmtsort ⟨wf_internal_gomodel h, wf_cmp h, wf_reflect h, wf_slices h, True.intro⟩

theorem wf_fmt {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.fmt G :=
  And.intro h.e_fmt ⟨wf_errors h, wf_internal_stringslite h, wf_strconv h, wf_unicode_utf8 h, wf_internal_fmtsort h, wf_io h, wf_reflect h, wf_sync h, wf_internal_gomodel h, True.intro⟩

theorem wf_github_com_anishathalye_porcupine {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.anishathalye.porcupine G :=
  And.intro h.e_github_com_anishathalye_porcupine ⟨wf_context h, wf_sort h, wf_time h, wf_fmt h, wf_strings h, True.intro⟩

theorem wf_internal_byteorder {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.byteorder G :=
  And.intro h.e_internal_byteorder True.intro

theorem wf_unique {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.unique G :=
  And.intro h.e_unique ⟨wf_sync h, True.intro⟩

theorem wf_net_netip {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.netip G :=
  And.intro h.e_net_netip ⟨wf_internal_bytealg h, wf_internal_byteorder h, wf_strconv h, wf_unique h, True.intro⟩

theorem wf_internal_filepathlite {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.filepathlite G :=
  And.intro h.e_internal_filepathlite ⟨wf_errors h, wf_internal_stringslite h, True.intro⟩

theorem wf_internal_oserror {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.oserror G :=
  And.intro h.e_internal_oserror ⟨wf_errors h, True.intro⟩

theorem wf_io_fs {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.io.fs G :=
  And.intro h.e_io_fs ⟨wf_time h, wf_internal_oserror h, wf_errors h, wf_io h, True.intro⟩

theorem wf_syscall {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.syscall G :=
  And.intro h.e_syscall ⟨wf_internal_gomodel h, wf_sync h, wf_errors h, wf_internal_strconv h, wf_internal_oserror h, True.intro⟩

theorem wf_internal_testlog {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.testlog G :=
  And.intro h.e_internal_testlog ⟨wf_sync h, wf_sync_atomic h, True.intro⟩

theorem wf_internal_syscall_unix {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.syscall.unix G :=
  And.intro h.e_internal_syscall_unix ⟨wf_syscall h, True.intro⟩

theorem wf_internal_poll {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.poll G :=
  And.intro h.e_internal_poll ⟨wf_internal_syscall_unix h, wf_sync h, wf_syscall h, wf_errors h, True.intro⟩

theorem wf_os {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.os G :=
  And.intro h.e_os ⟨wf_internal_gomodel h, wf_internal_bytealg h, wf_internal_filepathlite h, wf_io h, wf_io_fs h, wf_sync h, wf_syscall h, wf_internal_testlog h, wf_internal_poll h, wf_errors h, wf_sync_atomic h, wf_time h, wf_internal_strconv h, True.intro⟩

theorem wf_net {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net G :=
  And.intro h.e_net ⟨wf_net_netip h, wf_context h, wf_errors h, wf_internal_bytealg h, wf_os h, wf_internal_poll h, wf_syscall h, wf_time h, wf_io h, True.intro⟩

theorem wf_github_com_goose_lang_primitive {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.goose_lang.primitive G :=
  And.intro h.e_github_com_goose_lang_primitive True.intro

theorem wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest G :=
  And.intro h.e_github_com_mit_pdos_etcd_grove_examples_lib_lintest ⟨wf_sync h, wf_sync_atomic h, wf_time h, wf_github_com_anishathalye_porcupine h, True.intro⟩

theorem wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient G :=
  And.intro h.e_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient ⟨wf_sync h, wf_time h, wf_github_com_anishathalye_porcupine h, wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest h, True.intro⟩

theorem wf_github_com_mit_pdos_etcd_grove_examples_lib_remote {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote G :=
  And.intro h.e_github_com_mit_pdos_etcd_grove_examples_lib_remote ⟨wf_net h, wf_time h, wf_github_com_anishathalye_porcupine h, wf_github_com_goose_lang_primitive h, wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest h, wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient h, True.intro⟩

theorem wf_bytes {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.bytes G :=
  And.intro h.e_bytes ⟨wf_errors h, wf_io h, wf_unicode_utf8 h, wf_internal_bytealg h, wf_unicode h, True.intro⟩

theorem wf_bufio {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.bufio G :=
  And.intro h.e_bufio ⟨wf_bytes h, wf_errors h, wf_io h, wf_strings h, True.intro⟩

theorem wf_math {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.math G :=
  And.intro h.e_math ⟨wf_internal_gomodel h, True.intro⟩

theorem wf_encoding_binary {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.encoding.binary G :=
  And.intro h.e_encoding_binary ⟨wf_errors h, wf_io h, wf_math h, wf_reflect h, wf_slices h, wf_sync h, True.intro⟩

theorem wf_log {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.log G :=
  And.intro h.e_log ⟨wf_io h, wf_sync h, wf_sync_atomic h, True.intro⟩

theorem wf_math_rand {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.math.rand G :=
  And.intro h.e_math_rand ⟨wf_sync h, wf_sync_atomic h, True.intro⟩

theorem wf_gopkg_in_yaml_v2 {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.gopkg_in.yaml_v2 G :=
  And.intro h.e_gopkg_in_yaml_v2 True.intro

theorem wf_io_ioutil {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.io.ioutil G :=
  And.intro h.e_io_ioutil ⟨wf_io h, True.intro⟩

theorem wf_raxos_configuration {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.raxos.configuration G :=
  And.intro h.e_raxos_configuration ⟨wf_gopkg_in_yaml_v2 h, wf_io_ioutil h, wf_strconv h, True.intro⟩

theorem wf_google_golang_org_protobuf_reflect_protoreflect {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.reflect.protoreflect G :=
  And.intro h.e_google_golang_org_protobuf_reflect_protoreflect True.intro

theorem wf_google_golang_org_protobuf_internal_pragma {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.internal.pragma G :=
  And.intro h.e_google_golang_org_protobuf_internal_pragma ⟨wf_sync h, True.intro⟩

theorem wf_google_golang_org_protobuf_encoding_prototext {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.encoding.prototext G :=
  And.intro h.e_google_golang_org_protobuf_encoding_prototext ⟨wf_google_golang_org_protobuf_internal_pragma h, wf_google_golang_org_protobuf_reflect_protoreflect h, True.intro⟩

theorem wf_google_golang_org_protobuf_internal_impl {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.internal.impl G :=
  And.intro h.e_google_golang_org_protobuf_internal_impl ⟨wf_strconv h, wf_google_golang_org_protobuf_encoding_prototext h, wf_google_golang_org_protobuf_internal_pragma h, True.intro⟩

theorem wf_google_golang_org_protobuf_runtime_protoimpl {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.runtime.protoimpl G :=
  And.intro h.e_google_golang_org_protobuf_runtime_protoimpl ⟨wf_google_golang_org_protobuf_internal_impl h, True.intro⟩

theorem wf_google_golang_org_protobuf_encoding_protowire {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.encoding.protowire G :=
  And.intro h.e_google_golang_org_protobuf_encoding_protowire True.intro

theorem wf_google_golang_org_protobuf_proto {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.proto G :=
  And.intro h.e_google_golang_org_protobuf_proto ⟨wf_google_golang_org_protobuf_reflect_protoreflect h, wf_google_golang_org_protobuf_encoding_protowire h, wf_google_golang_org_protobuf_internal_pragma h, True.intro⟩

theorem wf_raxos_proto {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.raxos.proto G :=
  And.intro h.e_raxos_proto ⟨wf_io h, True.intro⟩

theorem wf_models_lab_pbcodec {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.models_lab.pbcodec G :=
  And.intro h.e_models_lab_pbcodec True.intro

theorem wf_raxos_proto_client {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.raxos.proto.client G :=
  And.intro h.e_raxos_proto_client ⟨wf_google_golang_org_protobuf_reflect_protoreflect h, wf_google_golang_org_protobuf_runtime_protoimpl h, wf_reflect h, wf_sync h, wf_encoding_binary h, wf_google_golang_org_protobuf_proto h, wf_io h, wf_raxos_proto h, wf_models_lab_pbcodec h, wf_sync_atomic h, True.intro⟩

theorem wf_google_golang_org_grpc_backoff {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.backoff G :=
  And.intro h.e_google_golang_org_grpc_backoff ⟨wf_time h, True.intro⟩

theorem wf_google_golang_org_grpc_grpclog_internal {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.grpclog.internal G :=
  And.intro h.e_google_golang_org_grpc_grpclog_internal ⟨wf_fmt h, wf_io h, wf_log h, wf_os h, True.intro⟩

theorem wf_google_golang_org_grpc_grpclog {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.grpclog G :=
  And.intro h.e_google_golang_org_grpc_grpclog ⟨wf_google_golang_org_grpc_grpclog_internal h, wf_io h, True.intro⟩

theorem wf_google_golang_org_grpc_connectivity {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.connectivity G :=
  And.intro h.e_google_golang_org_grpc_connectivity ⟨wf_google_golang_org_grpc_grpclog h, True.intro⟩

theorem wf_google_golang_org_grpc_internal {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal G :=
  And.intro h.e_google_golang_org_grpc_internal ⟨wf_context h, wf_time h, wf_google_golang_org_grpc_connectivity h, True.intro⟩

theorem wf_google_golang_org_grpc_codes {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.codes G :=
  And.intro h.e_google_golang_org_grpc_codes ⟨wf_strconv h, wf_google_golang_org_grpc_internal h, True.intro⟩

theorem wf_google_golang_org_protobuf_types_known_anypb {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.types.known.anypb G :=
  And.intro h.e_google_golang_org_protobuf_types_known_anypb ⟨wf_google_golang_org_protobuf_runtime_protoimpl h, wf_models_lab_pbcodec h, wf_sync_atomic h, True.intro⟩

theorem wf_google_golang_org_genproto_googleapis_rpc_status {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.genproto.googleapis.rpc.status G :=
  And.intro h.e_google_golang_org_genproto_googleapis_rpc_status ⟨wf_google_golang_org_protobuf_types_known_anypb h, wf_models_lab_pbcodec h, wf_sync_atomic h, wf_google_golang_org_protobuf_runtime_protoimpl h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_status {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.status G :=
  And.intro h.e_google_golang_org_grpc_internal_status ⟨wf_fmt h, wf_google_golang_org_genproto_googleapis_rpc_status h, wf_google_golang_org_grpc_codes h, wf_google_golang_org_protobuf_proto h, True.intro⟩

theorem wf_google_golang_org_grpc_status {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.status G :=
  And.intro h.e_google_golang_org_grpc_status ⟨wf_context h, wf_errors h, wf_fmt h, wf_google_golang_org_grpc_codes h, wf_google_golang_org_grpc_internal_status h, True.intro⟩

theorem wf_internal_godebug {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.godebug G :=
  And.intro h.e_internal_godebug ⟨wf_internal_gomodel h, wf_syscall h, True.intro⟩

theorem wf_net_url {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.url G :=
  And.intro h.e_net_url ⟨wf_errors h, wf_fmt h, wf_internal_godebug h, wf_net_netip h, wf_strconv h, wf_strings h, True.intro⟩

theorem wf_google_golang_org_grpc_keepalive {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.keepalive G :=
  And.intro h.e_google_golang_org_grpc_keepalive ⟨wf_time h, True.intro⟩

theorem wf_maps {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.maps G :=
  And.intro h.e_maps ⟨wf_iter h, True.intro⟩

theorem wf_google_golang_org_grpc_attributes {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.attributes G :=
  And.intro h.e_google_golang_org_grpc_attributes ⟨wf_iter h, wf_maps h, True.intro⟩

theorem wf_google_golang_org_grpc_credentials {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.credentials G :=
  And.intro h.e_google_golang_org_grpc_credentials ⟨wf_context h, wf_net h, wf_google_golang_org_grpc_grpclog h, True.intro⟩

theorem wf_google_golang_org_grpc_metadata {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.metadata G :=
  And.intro h.e_google_golang_org_grpc_metadata ⟨wf_context h, wf_fmt h, wf_strings h, wf_google_golang_org_grpc_internal h, True.intro⟩

theorem wf_google_golang_org_grpc_stats {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.stats G :=
  And.intro h.e_google_golang_org_grpc_stats ⟨wf_context h, wf_net h, wf_time h, wf_google_golang_org_grpc_metadata h, True.intro⟩

theorem wf_google_golang_org_grpc_experimental_stats {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.experimental.stats G :=
  And.intro h.e_google_golang_org_grpc_experimental_stats ⟨wf_google_golang_org_grpc_grpclog h, wf_google_golang_org_grpc_internal h, wf_google_golang_org_grpc_stats h, True.intro⟩

theorem wf_google_golang_org_grpc_serviceconfig {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.serviceconfig G :=
  And.intro h.e_google_golang_org_grpc_serviceconfig True.intro

theorem wf_google_golang_org_grpc_resolver {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.resolver G :=
  And.intro h.e_google_golang_org_grpc_resolver ⟨wf_strings h, wf_context h, wf_net h, wf_net_url h, wf_google_golang_org_grpc_attributes h, wf_google_golang_org_grpc_credentials h, wf_google_golang_org_grpc_experimental_stats h, wf_google_golang_org_grpc_serviceconfig h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_resolver_passthrough {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.resolver.passthrough G :=
  And.intro h.e_google_golang_org_grpc_internal_resolver_passthrough ⟨wf_errors h, wf_google_golang_org_grpc_resolver h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_resolver_unix {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.resolver.unix G :=
  And.intro h.e_google_golang_org_grpc_internal_resolver_unix ⟨wf_google_golang_org_grpc_resolver h, True.intro⟩

theorem wf_google_golang_org_grpc_resolver_dns {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.resolver.dns G :=
  And.intro h.e_google_golang_org_grpc_resolver_dns True.intro

theorem wf_google_golang_org_grpc_encoding_internal {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.encoding.internal G :=
  And.intro h.e_google_golang_org_grpc_encoding_internal True.intro

theorem wf_google_golang_org_grpc_internal_grpcutil {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.grpcutil G :=
  And.intro h.e_google_golang_org_grpc_internal_grpcutil ⟨wf_strings h, wf_strconv h, wf_time h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_mem {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.mem G :=
  And.intro h.e_google_golang_org_grpc_internal_mem ⟨wf_fmt h, wf_math_bits h, wf_slices h, wf_sync h, wf_google_golang_org_grpc_internal h, True.intro⟩

theorem wf_google_golang_org_grpc_mem {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.mem G :=
  And.intro h.e_google_golang_org_grpc_mem ⟨wf_fmt h, wf_google_golang_org_grpc_internal h, wf_google_golang_org_grpc_internal_mem h, wf_io h, wf_sync h, wf_sync_atomic h, True.intro⟩

theorem wf_google_golang_org_grpc_encoding {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.encoding G :=
  And.intro h.e_google_golang_org_grpc_encoding ⟨wf_io h, wf_slices h, wf_strings h, wf_google_golang_org_grpc_encoding_internal h, wf_google_golang_org_grpc_internal_grpcutil h, wf_google_golang_org_grpc_mem h, True.intro⟩

theorem wf_google_golang_org_protobuf_runtime_protoiface {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.runtime.protoiface G :=
  And.intro h.e_google_golang_org_protobuf_runtime_protoiface True.intro

theorem wf_google_golang_org_protobuf_protoadapt {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.protobuf.protoadapt G :=
  And.intro h.e_google_golang_org_protobuf_protoadapt ⟨wf_google_golang_org_protobuf_proto h, wf_google_golang_org_protobuf_runtime_protoiface h, True.intro⟩

theorem wf_google_golang_org_grpc_encoding_proto {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.encoding.proto G :=
  And.intro h.e_google_golang_org_grpc_encoding_proto ⟨wf_fmt h, wf_google_golang_org_grpc_encoding h, wf_google_golang_org_grpc_mem h, wf_google_golang_org_protobuf_proto h, wf_google_golang_org_protobuf_protoadapt h, True.intro⟩

theorem wf_google_golang_org_grpc_channelz {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.channelz G :=
  And.intro h.e_google_golang_org_grpc_channelz True.intro

theorem wf_google_golang_org_grpc_credentials_insecure {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.credentials.insecure G :=
  And.intro h.e_google_golang_org_grpc_credentials_insecure ⟨wf_google_golang_org_grpc_credentials h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_backoff {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.backoff G :=
  And.intro h.e_google_golang_org_grpc_internal_backoff ⟨wf_errors h, wf_google_golang_org_grpc_backoff h, True.intro⟩

theorem wf_regexp {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.regexp G :=
  And.intro h.e_regexp ⟨wf_sync h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_binarylog {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.binarylog G :=
  And.intro h.e_google_golang_org_grpc_internal_binarylog ⟨wf_fmt h, wf_os h, wf_google_golang_org_grpc_grpclog h, wf_errors h, wf_regexp h, wf_strconv h, wf_strings h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_transport_networktype {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.transport.networktype G :=
  And.intro h.e_google_golang_org_grpc_internal_transport_networktype ⟨wf_google_golang_org_grpc_resolver h, True.intro⟩

theorem wf_encoding_base64 {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.encoding.base64 G :=
  And.intro h.e_encoding_base64 ⟨wf_internal_byteorder h, wf_strconv h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_metadata {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.metadata G :=
  And.intro h.e_google_golang_org_grpc_internal_metadata ⟨wf_fmt h, wf_strings h, wf_google_golang_org_grpc_metadata h, True.intro⟩

theorem wf_google_golang_org_grpc_peer {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.peer G :=
  And.intro h.e_google_golang_org_grpc_peer ⟨wf_context h, wf_fmt h, wf_net h, wf_strings h, wf_google_golang_org_grpc_credentials h, True.intro⟩

theorem wf_compress_gzip {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.compress.gzip G :=
  And.intro h.e_compress_gzip ⟨wf_encoding_binary h, wf_errors h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_buffer {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.buffer G :=
  And.intro h.e_google_golang_org_grpc_internal_buffer ⟨wf_errors h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_grpcsync {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.grpcsync G :=
  And.intro h.e_google_golang_org_grpc_internal_grpcsync ⟨wf_google_golang_org_grpc_internal_buffer h, wf_sync_atomic h, True.intro⟩

theorem wf_google_golang_org_grpc_internal_stats {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.stats G :=
  And.intro h.e_google_golang_org_grpc_internal_stats ⟨wf_context h, wf_google_golang_org_grpc_stats h, True.intro⟩

theorem wf_google_golang_org_grpc_tap {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.tap G :=
  And.intro h.e_google_golang_org_grpc_tap True.intro

theorem wf_google_golang_org_grpc_internal_serviceconfig {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.serviceconfig G :=
  And.intro h.e_google_golang_org_grpc_internal_serviceconfig ⟨wf_time h, wf_google_golang_org_grpc_codes h, wf_google_golang_org_grpc_grpclog h, True.intro⟩

theorem wf_google_golang_org_grpc {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.google_golang_org.grpc G :=
  And.intro h.e_google_golang_org_grpc ⟨wf_time h, wf_google_golang_org_grpc_backoff h, wf_context h, wf_io h, wf_google_golang_org_grpc_codes h, wf_google_golang_org_grpc_status h, wf_errors h, wf_fmt h, wf_math h, wf_net_url h, wf_strings h, wf_sync h, wf_google_golang_org_grpc_connectivity h, wf_google_golang_org_grpc_internal h, wf_google_golang_org_grpc_keepalive h, wf_google_golang_org_grpc_resolver h, wf_google_golang_org_grpc_internal_resolver_passthrough h, wf_google_golang_org_grpc_internal_resolver_unix h, wf_google_golang_org_grpc_resolver_dns h, wf_google_golang_org_grpc_encoding h, wf_google_golang_org_grpc_encoding_proto h, wf_google_golang_org_grpc_mem h, wf_net h, wf_google_golang_org_grpc_channelz h, wf_google_golang_org_grpc_credentials h, wf_google_golang_org_grpc_credentials_insecure h, wf_google_golang_org_grpc_internal_backoff h, wf_google_golang_org_grpc_internal_binarylog h, wf_google_golang_org_grpc_stats h, wf_os h, wf_google_golang_org_grpc_internal_transport_networktype h, wf_google_golang_org_grpc_serviceconfig h, wf_encoding_base64 h, wf_strconv h, wf_unicode_utf8 h, wf_google_golang_org_grpc_metadata h, wf_encoding_binary h, wf_google_golang_org_grpc_internal_grpcutil h, wf_google_golang_org_grpc_internal_metadata h, wf_google_golang_org_grpc_internal_status h, wf_google_golang_org_grpc_peer h, wf_google_golang_org_protobuf_proto h, wf_compress_gzip h, wf_google_golang_org_grpc_grpclog h, wf_google_golang_org_grpc_internal_grpcsync h, wf_google_golang_org_grpc_internal_stats h, wf_google_golang_org_grpc_tap h, wf_google_golang_org_grpc_internal_serviceconfig h, wf_sync_atomic h, wf_bytes h, True.intro⟩

theorem wf_github_com_go_redis_redis_v8 {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.go_redis.redis.v8 G :=
  And.intro h.e_github_com_go_redis_redis_v8 True.intro

theorem wf_encoding_gob {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.encoding.gob G :=
  And.intro h.e_encoding_gob True.intro

theorem wf_raxos_common {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.raxos.common G :=
  And.intro h.e_raxos_common ⟨wf_bytes h, wf_encoding_gob h, wf_raxos_proto h, wf_time h, True.intro⟩

theorem wf_raxos_replica_src {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.raxos.replica.src G :=
  And.intro h.e_raxos_replica_src ⟨wf_fmt h, wf_log h, wf_os h, wf_raxos_proto_client h, wf_strconv h, wf_sync h, wf_context h, wf_google_golang_org_protobuf_reflect_protoreflect h, wf_google_golang_org_protobuf_runtime_protoimpl h, wf_reflect h, wf_google_golang_org_grpc h, wf_google_golang_org_grpc_codes h, wf_google_golang_org_grpc_status h, wf_github_com_go_redis_redis_v8 h, wf_models_lab_pbcodec h, wf_sync_atomic h, wf_math_rand h, wf_time h, wf_bufio h, wf_net h, wf_raxos_common h, wf_raxos_configuration h, wf_sort h, wf_strings h, wf_encoding_binary h, wf_io h, wf_raxos_proto h, True.intro⟩

theorem wf_raxos_examples_quepaxanet {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.raxos.examples.quepaxanet G :=
  And.intro h.e_raxos_examples_quepaxanet ⟨wf_strings h, wf_github_com_mit_pdos_etcd_grove_examples_lib_scw h, wf_github_com_anishathalye_porcupine h, wf_github_com_mit_pdos_etcd_grove_examples_lib_remote h, wf_bufio h, wf_encoding_binary h, wf_io h, wf_log h, wf_math_rand h, wf_net h, wf_os h, wf_sync h, wf_time h, wf_raxos_configuration h, wf_raxos_proto_client h, wf_raxos_replica_src h, True.intro⟩

theorem wfO_unsafe {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.«unsafe» (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.«unsafe» ∉ ownedPkgs) (hS _ hm))).trans
    h.e_unsafe) True.intro

theorem wfO_internal_gomodel {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.gomodel (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.gomodel ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_gomodel) ⟨wfO_unsafe h S hS, True.intro⟩

theorem wfO_internal_bytealg {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.bytealg (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.bytealg ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_bytealg) ⟨wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_unicode_utf8 {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.unicode.utf8 (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.unicode.utf8 ∉ ownedPkgs) (hS _ hm))).trans
    h.e_unicode_utf8) True.intro

theorem wfO_internal_stringslite {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.stringslite (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.stringslite ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_stringslite) ⟨wfO_internal_bytealg h S hS, True.intro⟩

theorem wfO_unicode {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.unicode (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.unicode ∉ ownedPkgs) (hS _ hm))).trans
    h.e_unicode) True.intro

theorem wfO_internal_abi {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.abi (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.abi ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_abi) True.intro

theorem wfO_internal_reflectcore {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.reflectcore (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.reflectcore ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_reflectcore) True.intro

theorem wfO_internal_reflectlite {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.reflectlite (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.reflectlite ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_reflectlite) ⟨wfO_internal_abi h S hS, wfO_internal_gomodel h S hS, wfO_internal_reflectcore h S hS, True.intro⟩

theorem wfO_errors {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.errors (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.errors ∉ ownedPkgs) (hS _ hm))).trans
    h.e_errors) ⟨wfO_internal_reflectlite h S hS, True.intro⟩

theorem wfO_sync_atomic {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.sync.atomic (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.sync.atomic ∉ ownedPkgs) (hS _ hm))).trans
    h.e_sync_atomic) True.intro

theorem wfO_internal_race {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.race (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.race ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_race) ⟨wfO_unsafe h S hS, True.intro⟩

theorem wfO_internal_sync {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.sync (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.sync ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_sync) ⟨wfO_sync_atomic h S hS, wfO_unsafe h S hS, wfO_internal_race h S hS, wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_internal_synctest {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.synctest (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.synctest ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_synctest) True.intro

theorem wfO_sync {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.sync (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.sync ∉ ownedPkgs) (hS _ hm))).trans
    h.e_sync) ⟨wfO_sync_atomic h S hS, wfO_internal_gomodel h S hS, wfO_internal_sync h S hS, wfO_internal_race h S hS, wfO_internal_synctest h S hS, True.intro⟩

theorem wfO_io {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.io (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.io ∉ ownedPkgs) (hS _ hm))).trans
    h.e_io) ⟨wfO_errors h S hS, wfO_sync h S hS, True.intro⟩

theorem wfO_strings {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.strings (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.strings ∉ ownedPkgs) (hS _ hm))).trans
    h.e_strings) ⟨wfO_internal_gomodel h S hS, wfO_internal_bytealg h S hS, wfO_unicode_utf8 h S hS, wfO_internal_stringslite h S hS, wfO_unicode h S hS, wfO_io h S hS, wfO_sync h S hS, True.intro⟩

theorem wfO_github_com_mit_pdos_etcd_grove_examples_lib_scw {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_mit_pdos_etcd_grove_examples_lib_scw) True.intro

theorem wfO_time {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.time (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.time ∉ ownedPkgs) (hS _ hm))).trans
    h.e_time) ⟨wfO_errors h S hS, wfO_internal_gomodel h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_context {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.context (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.context ∉ ownedPkgs) (hS _ hm))).trans
    h.e_context) ⟨wfO_errors h S hS, wfO_internal_reflectlite h S hS, wfO_sync h S hS, wfO_sync_atomic h S hS, wfO_time h S hS, True.intro⟩

theorem wfO_math_bits {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.math.bits (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.math.bits ∉ ownedPkgs) (hS _ hm))).trans
    h.e_math_bits) ⟨wfO_unsafe h S hS, True.intro⟩

theorem wfO_cmp {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.cmp (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.cmp ∉ ownedPkgs) (hS _ hm))).trans
    h.e_cmp) True.intro

theorem wfO_iter {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.iter (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.iter ∉ ownedPkgs) (hS _ hm))).trans
    h.e_iter) True.intro

theorem wfO_slices {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.slices (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.slices ∉ ownedPkgs) (hS _ hm))).trans
    h.e_slices) ⟨wfO_cmp h S hS, wfO_iter h S hS, wfO_math_bits h S hS, True.intro⟩

theorem wfO_sort {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.sort (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.sort ∉ ownedPkgs) (hS _ hm))).trans
    h.e_sort) ⟨wfO_internal_reflectlite h S hS, wfO_math_bits h S hS, wfO_slices h S hS, True.intro⟩

theorem wfO_internal_strconv {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.strconv (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.strconv ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_strconv) ⟨wfO_math_bits h S hS, True.intro⟩

theorem wfO_strconv {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.strconv (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.strconv ∉ ownedPkgs) (hS _ hm))).trans
    h.e_strconv) ⟨wfO_errors h S hS, wfO_internal_strconv h S hS, wfO_internal_stringslite h S hS, wfO_unicode_utf8 h S hS, True.intro⟩

theorem wfO_reflect {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.reflect (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.reflect ∉ ownedPkgs) (hS _ hm))).trans
    h.e_reflect) ⟨wfO_internal_gomodel h S hS, wfO_internal_reflectcore h S hS, wfO_unsafe h S hS, wfO_iter h S hS, wfO_strconv h S hS, True.intro⟩

theorem wfO_internal_fmtsort {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.fmtsort (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.fmtsort ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_fmtsort) ⟨wfO_internal_gomodel h S hS, wfO_cmp h S hS, wfO_reflect h S hS, wfO_slices h S hS, True.intro⟩

theorem wfO_fmt {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.fmt (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.fmt ∉ ownedPkgs) (hS _ hm))).trans
    h.e_fmt) ⟨wfO_errors h S hS, wfO_internal_stringslite h S hS, wfO_strconv h S hS, wfO_unicode_utf8 h S hS, wfO_internal_fmtsort h S hS, wfO_io h S hS, wfO_reflect h S hS, wfO_sync h S hS, wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_github_com_anishathalye_porcupine {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.anishathalye.porcupine (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.anishathalye.porcupine ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_anishathalye_porcupine) ⟨wfO_context h S hS, wfO_sort h S hS, wfO_time h S hS, wfO_fmt h S hS, wfO_strings h S hS, True.intro⟩

theorem wfO_internal_byteorder {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.byteorder (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.byteorder ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_byteorder) True.intro

theorem wfO_unique {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.unique (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.unique ∉ ownedPkgs) (hS _ hm))).trans
    h.e_unique) ⟨wfO_sync h S hS, True.intro⟩

theorem wfO_net_netip {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.net.netip (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.net.netip ∉ ownedPkgs) (hS _ hm))).trans
    h.e_net_netip) ⟨wfO_internal_bytealg h S hS, wfO_internal_byteorder h S hS, wfO_strconv h S hS, wfO_unique h S hS, True.intro⟩

theorem wfO_internal_filepathlite {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.filepathlite (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.filepathlite ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_filepathlite) ⟨wfO_errors h S hS, wfO_internal_stringslite h S hS, True.intro⟩

theorem wfO_internal_oserror {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.oserror (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.oserror ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_oserror) ⟨wfO_errors h S hS, True.intro⟩

theorem wfO_io_fs {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.io.fs (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.io.fs ∉ ownedPkgs) (hS _ hm))).trans
    h.e_io_fs) ⟨wfO_time h S hS, wfO_internal_oserror h S hS, wfO_errors h S hS, wfO_io h S hS, True.intro⟩

theorem wfO_syscall {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.syscall (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.syscall ∉ ownedPkgs) (hS _ hm))).trans
    h.e_syscall) ⟨wfO_internal_gomodel h S hS, wfO_sync h S hS, wfO_errors h S hS, wfO_internal_strconv h S hS, wfO_internal_oserror h S hS, True.intro⟩

theorem wfO_internal_testlog {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.testlog (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.testlog ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_testlog) ⟨wfO_sync h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_internal_syscall_unix {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.syscall.unix (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.syscall.unix ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_syscall_unix) ⟨wfO_syscall h S hS, True.intro⟩

theorem wfO_internal_poll {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.poll (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.poll ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_poll) ⟨wfO_internal_syscall_unix h S hS, wfO_sync h S hS, wfO_syscall h S hS, wfO_errors h S hS, True.intro⟩

theorem wfO_os {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.os (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.os ∉ ownedPkgs) (hS _ hm))).trans
    h.e_os) ⟨wfO_internal_gomodel h S hS, wfO_internal_bytealg h S hS, wfO_internal_filepathlite h S hS, wfO_io h S hS, wfO_io_fs h S hS, wfO_sync h S hS, wfO_syscall h S hS, wfO_internal_testlog h S hS, wfO_internal_poll h S hS, wfO_errors h S hS, wfO_sync_atomic h S hS, wfO_time h S hS, wfO_internal_strconv h S hS, True.intro⟩

theorem wfO_net {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.net (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.net ∉ ownedPkgs) (hS _ hm))).trans
    h.e_net) ⟨wfO_net_netip h S hS, wfO_context h S hS, wfO_errors h S hS, wfO_internal_bytealg h S hS, wfO_os h S hS, wfO_internal_poll h S hS, wfO_syscall h S hS, wfO_time h S hS, wfO_io h S hS, True.intro⟩

theorem wfO_github_com_goose_lang_primitive {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.goose_lang.primitive (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.goose_lang.primitive ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_goose_lang_primitive) True.intro

theorem wfO_github_com_mit_pdos_etcd_grove_examples_lib_lintest {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_mit_pdos_etcd_grove_examples_lib_lintest) ⟨wfO_sync h S hS, wfO_sync_atomic h S hS, wfO_time h S hS, wfO_github_com_anishathalye_porcupine h S hS, True.intro⟩

theorem wfO_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient) ⟨wfO_sync h S hS, wfO_time h S hS, wfO_github_com_anishathalye_porcupine h S hS, wfO_github_com_mit_pdos_etcd_grove_examples_lib_lintest h S hS, True.intro⟩

theorem wfO_github_com_mit_pdos_etcd_grove_examples_lib_remote {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_mit_pdos_etcd_grove_examples_lib_remote) ⟨wfO_net h S hS, wfO_time h S hS, wfO_github_com_anishathalye_porcupine h S hS, wfO_github_com_goose_lang_primitive h S hS, wfO_github_com_mit_pdos_etcd_grove_examples_lib_lintest h S hS, wfO_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient h S hS, True.intro⟩

theorem wfO_bytes {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.bytes (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.bytes ∉ ownedPkgs) (hS _ hm))).trans
    h.e_bytes) ⟨wfO_errors h S hS, wfO_io h S hS, wfO_unicode_utf8 h S hS, wfO_internal_bytealg h S hS, wfO_unicode h S hS, True.intro⟩

theorem wfO_bufio {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.bufio (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.bufio ∉ ownedPkgs) (hS _ hm))).trans
    h.e_bufio) ⟨wfO_bytes h S hS, wfO_errors h S hS, wfO_io h S hS, wfO_strings h S hS, True.intro⟩

theorem wfO_math {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.math (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.math ∉ ownedPkgs) (hS _ hm))).trans
    h.e_math) ⟨wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_encoding_binary {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.encoding.binary (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.encoding.binary ∉ ownedPkgs) (hS _ hm))).trans
    h.e_encoding_binary) ⟨wfO_errors h S hS, wfO_io h S hS, wfO_math h S hS, wfO_reflect h S hS, wfO_slices h S hS, wfO_sync h S hS, True.intro⟩

theorem wfO_log {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.log (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.log ∉ ownedPkgs) (hS _ hm))).trans
    h.e_log) ⟨wfO_io h S hS, wfO_sync h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_math_rand {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.math.rand (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.math.rand ∉ ownedPkgs) (hS _ hm))).trans
    h.e_math_rand) ⟨wfO_sync h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_gopkg_in_yaml_v2 {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.gopkg_in.yaml_v2 (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.gopkg_in.yaml_v2 ∉ ownedPkgs) (hS _ hm))).trans
    h.e_gopkg_in_yaml_v2) True.intro

theorem wfO_io_ioutil {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.io.ioutil (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.io.ioutil ∉ ownedPkgs) (hS _ hm))).trans
    h.e_io_ioutil) ⟨wfO_io h S hS, True.intro⟩

theorem wfO_raxos_configuration {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.raxos.configuration (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.raxos.configuration ∉ ownedPkgs) (hS _ hm))).trans
    h.e_raxos_configuration) ⟨wfO_gopkg_in_yaml_v2 h S hS, wfO_io_ioutil h S hS, wfO_strconv h S hS, True.intro⟩

theorem wfO_google_golang_org_protobuf_reflect_protoreflect {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.reflect.protoreflect (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.reflect.protoreflect ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_reflect_protoreflect) True.intro

theorem wfO_google_golang_org_protobuf_internal_pragma {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.internal.pragma (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.internal.pragma ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_internal_pragma) ⟨wfO_sync h S hS, True.intro⟩

theorem wfO_google_golang_org_protobuf_encoding_prototext {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.encoding.prototext (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.encoding.prototext ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_encoding_prototext) ⟨wfO_google_golang_org_protobuf_internal_pragma h S hS, wfO_google_golang_org_protobuf_reflect_protoreflect h S hS, True.intro⟩

theorem wfO_google_golang_org_protobuf_internal_impl {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.internal.impl (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.internal.impl ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_internal_impl) ⟨wfO_strconv h S hS, wfO_google_golang_org_protobuf_encoding_prototext h S hS, wfO_google_golang_org_protobuf_internal_pragma h S hS, True.intro⟩

theorem wfO_google_golang_org_protobuf_runtime_protoimpl {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.runtime.protoimpl (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.runtime.protoimpl ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_runtime_protoimpl) ⟨wfO_google_golang_org_protobuf_internal_impl h S hS, True.intro⟩

theorem wfO_google_golang_org_protobuf_encoding_protowire {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.encoding.protowire (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.encoding.protowire ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_encoding_protowire) True.intro

theorem wfO_google_golang_org_protobuf_proto {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.proto (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.proto ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_proto) ⟨wfO_google_golang_org_protobuf_reflect_protoreflect h S hS, wfO_google_golang_org_protobuf_encoding_protowire h S hS, wfO_google_golang_org_protobuf_internal_pragma h S hS, True.intro⟩

theorem wfO_raxos_proto {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.raxos.proto (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.raxos.proto ∉ ownedPkgs) (hS _ hm))).trans
    h.e_raxos_proto) ⟨wfO_io h S hS, True.intro⟩

theorem wfO_models_lab_pbcodec {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.models_lab.pbcodec (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.models_lab.pbcodec ∉ ownedPkgs) (hS _ hm))).trans
    h.e_models_lab_pbcodec) True.intro

theorem wfO_raxos_proto_client {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.raxos.proto.client (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.raxos.proto.client ∉ ownedPkgs) (hS _ hm))).trans
    h.e_raxos_proto_client) ⟨wfO_google_golang_org_protobuf_reflect_protoreflect h S hS, wfO_google_golang_org_protobuf_runtime_protoimpl h S hS, wfO_reflect h S hS, wfO_sync h S hS, wfO_encoding_binary h S hS, wfO_google_golang_org_protobuf_proto h S hS, wfO_io h S hS, wfO_raxos_proto h S hS, wfO_models_lab_pbcodec h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_backoff {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.backoff (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.backoff ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_backoff) ⟨wfO_time h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_grpclog_internal {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.grpclog.internal (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.grpclog.internal ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_grpclog_internal) ⟨wfO_fmt h S hS, wfO_io h S hS, wfO_log h S hS, wfO_os h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_grpclog {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.grpclog (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.grpclog ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_grpclog) ⟨wfO_google_golang_org_grpc_grpclog_internal h S hS, wfO_io h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_connectivity {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.connectivity (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.connectivity ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_connectivity) ⟨wfO_google_golang_org_grpc_grpclog h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal) ⟨wfO_context h S hS, wfO_time h S hS, wfO_google_golang_org_grpc_connectivity h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_codes {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.codes (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.codes ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_codes) ⟨wfO_strconv h S hS, wfO_google_golang_org_grpc_internal h S hS, True.intro⟩

theorem wfO_google_golang_org_protobuf_types_known_anypb {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.types.known.anypb (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.types.known.anypb ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_types_known_anypb) ⟨wfO_google_golang_org_protobuf_runtime_protoimpl h S hS, wfO_models_lab_pbcodec h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_google_golang_org_genproto_googleapis_rpc_status {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.genproto.googleapis.rpc.status (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.genproto.googleapis.rpc.status ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_genproto_googleapis_rpc_status) ⟨wfO_google_golang_org_protobuf_types_known_anypb h S hS, wfO_models_lab_pbcodec h S hS, wfO_sync_atomic h S hS, wfO_google_golang_org_protobuf_runtime_protoimpl h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_status {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.status (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.status ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_status) ⟨wfO_fmt h S hS, wfO_google_golang_org_genproto_googleapis_rpc_status h S hS, wfO_google_golang_org_grpc_codes h S hS, wfO_google_golang_org_protobuf_proto h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_status {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.status (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.status ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_status) ⟨wfO_context h S hS, wfO_errors h S hS, wfO_fmt h S hS, wfO_google_golang_org_grpc_codes h S hS, wfO_google_golang_org_grpc_internal_status h S hS, True.intro⟩

theorem wfO_internal_godebug {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.godebug (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.godebug ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_godebug) ⟨wfO_internal_gomodel h S hS, wfO_syscall h S hS, True.intro⟩

theorem wfO_net_url {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.net.url (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.net.url ∉ ownedPkgs) (hS _ hm))).trans
    h.e_net_url) ⟨wfO_errors h S hS, wfO_fmt h S hS, wfO_internal_godebug h S hS, wfO_net_netip h S hS, wfO_strconv h S hS, wfO_strings h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_keepalive {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.keepalive (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.keepalive ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_keepalive) ⟨wfO_time h S hS, True.intro⟩

theorem wfO_maps {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.maps (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.maps ∉ ownedPkgs) (hS _ hm))).trans
    h.e_maps) ⟨wfO_iter h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_attributes {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.attributes (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.attributes ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_attributes) ⟨wfO_iter h S hS, wfO_maps h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_credentials {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.credentials (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.credentials ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_credentials) ⟨wfO_context h S hS, wfO_net h S hS, wfO_google_golang_org_grpc_grpclog h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_metadata {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.metadata (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.metadata ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_metadata) ⟨wfO_context h S hS, wfO_fmt h S hS, wfO_strings h S hS, wfO_google_golang_org_grpc_internal h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_stats {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.stats (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.stats ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_stats) ⟨wfO_context h S hS, wfO_net h S hS, wfO_time h S hS, wfO_google_golang_org_grpc_metadata h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_experimental_stats {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.experimental.stats (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.experimental.stats ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_experimental_stats) ⟨wfO_google_golang_org_grpc_grpclog h S hS, wfO_google_golang_org_grpc_internal h S hS, wfO_google_golang_org_grpc_stats h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_serviceconfig {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.serviceconfig (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.serviceconfig ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_serviceconfig) True.intro

theorem wfO_google_golang_org_grpc_resolver {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.resolver (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.resolver ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_resolver) ⟨wfO_strings h S hS, wfO_context h S hS, wfO_net h S hS, wfO_net_url h S hS, wfO_google_golang_org_grpc_attributes h S hS, wfO_google_golang_org_grpc_credentials h S hS, wfO_google_golang_org_grpc_experimental_stats h S hS, wfO_google_golang_org_grpc_serviceconfig h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_resolver_passthrough {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.resolver.passthrough (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.resolver.passthrough ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_resolver_passthrough) ⟨wfO_errors h S hS, wfO_google_golang_org_grpc_resolver h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_resolver_unix {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.resolver.unix (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.resolver.unix ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_resolver_unix) ⟨wfO_google_golang_org_grpc_resolver h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_resolver_dns {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.resolver.dns (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.resolver.dns ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_resolver_dns) True.intro

theorem wfO_google_golang_org_grpc_encoding_internal {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.encoding.internal (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.encoding.internal ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_encoding_internal) True.intro

theorem wfO_google_golang_org_grpc_internal_grpcutil {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.grpcutil (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.grpcutil ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_grpcutil) ⟨wfO_strings h S hS, wfO_strconv h S hS, wfO_time h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_mem {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.mem (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.mem ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_mem) ⟨wfO_fmt h S hS, wfO_math_bits h S hS, wfO_slices h S hS, wfO_sync h S hS, wfO_google_golang_org_grpc_internal h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_mem {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.mem (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.mem ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_mem) ⟨wfO_fmt h S hS, wfO_google_golang_org_grpc_internal h S hS, wfO_google_golang_org_grpc_internal_mem h S hS, wfO_io h S hS, wfO_sync h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_encoding {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.encoding (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.encoding ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_encoding) ⟨wfO_io h S hS, wfO_slices h S hS, wfO_strings h S hS, wfO_google_golang_org_grpc_encoding_internal h S hS, wfO_google_golang_org_grpc_internal_grpcutil h S hS, wfO_google_golang_org_grpc_mem h S hS, True.intro⟩

theorem wfO_google_golang_org_protobuf_runtime_protoiface {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.runtime.protoiface (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.runtime.protoiface ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_runtime_protoiface) True.intro

theorem wfO_google_golang_org_protobuf_protoadapt {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.protoadapt (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.protobuf.protoadapt ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_protobuf_protoadapt) ⟨wfO_google_golang_org_protobuf_proto h S hS, wfO_google_golang_org_protobuf_runtime_protoiface h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_encoding_proto {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.encoding.proto (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.encoding.proto ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_encoding_proto) ⟨wfO_fmt h S hS, wfO_google_golang_org_grpc_encoding h S hS, wfO_google_golang_org_grpc_mem h S hS, wfO_google_golang_org_protobuf_proto h S hS, wfO_google_golang_org_protobuf_protoadapt h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_channelz {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.channelz (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.channelz ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_channelz) True.intro

theorem wfO_google_golang_org_grpc_credentials_insecure {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.credentials.insecure (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.credentials.insecure ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_credentials_insecure) ⟨wfO_google_golang_org_grpc_credentials h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_backoff {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.backoff (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.backoff ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_backoff) ⟨wfO_errors h S hS, wfO_google_golang_org_grpc_backoff h S hS, True.intro⟩

theorem wfO_regexp {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.regexp (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.regexp ∉ ownedPkgs) (hS _ hm))).trans
    h.e_regexp) ⟨wfO_sync h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_binarylog {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.binarylog (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.binarylog ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_binarylog) ⟨wfO_fmt h S hS, wfO_os h S hS, wfO_google_golang_org_grpc_grpclog h S hS, wfO_errors h S hS, wfO_regexp h S hS, wfO_strconv h S hS, wfO_strings h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_transport_networktype {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.transport.networktype (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.transport.networktype ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_transport_networktype) ⟨wfO_google_golang_org_grpc_resolver h S hS, True.intro⟩

theorem wfO_encoding_base64 {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.encoding.base64 (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.encoding.base64 ∉ ownedPkgs) (hS _ hm))).trans
    h.e_encoding_base64) ⟨wfO_internal_byteorder h S hS, wfO_strconv h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_metadata {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.metadata (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.metadata ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_metadata) ⟨wfO_fmt h S hS, wfO_strings h S hS, wfO_google_golang_org_grpc_metadata h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_peer {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.peer (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.peer ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_peer) ⟨wfO_context h S hS, wfO_fmt h S hS, wfO_net h S hS, wfO_strings h S hS, wfO_google_golang_org_grpc_credentials h S hS, True.intro⟩

theorem wfO_compress_gzip {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.compress.gzip (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.compress.gzip ∉ ownedPkgs) (hS _ hm))).trans
    h.e_compress_gzip) ⟨wfO_encoding_binary h S hS, wfO_errors h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_buffer {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.buffer (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.buffer ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_buffer) ⟨wfO_errors h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_grpcsync {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.grpcsync (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.grpcsync ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_grpcsync) ⟨wfO_google_golang_org_grpc_internal_buffer h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_internal_stats {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.stats (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.stats ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_stats) ⟨wfO_context h S hS, wfO_google_golang_org_grpc_stats h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc_tap {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.tap (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.tap ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_tap) True.intro

theorem wfO_google_golang_org_grpc_internal_serviceconfig {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.serviceconfig (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc.internal.serviceconfig ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc_internal_serviceconfig) ⟨wfO_time h S hS, wfO_google_golang_org_grpc_codes h S hS, wfO_google_golang_org_grpc_grpclog h S hS, True.intro⟩

theorem wfO_google_golang_org_grpc {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.google_golang_org.grpc (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.google_golang_org.grpc ∉ ownedPkgs) (hS _ hm))).trans
    h.e_google_golang_org_grpc) ⟨wfO_time h S hS, wfO_google_golang_org_grpc_backoff h S hS, wfO_context h S hS, wfO_io h S hS, wfO_google_golang_org_grpc_codes h S hS, wfO_google_golang_org_grpc_status h S hS, wfO_errors h S hS, wfO_fmt h S hS, wfO_math h S hS, wfO_net_url h S hS, wfO_strings h S hS, wfO_sync h S hS, wfO_google_golang_org_grpc_connectivity h S hS, wfO_google_golang_org_grpc_internal h S hS, wfO_google_golang_org_grpc_keepalive h S hS, wfO_google_golang_org_grpc_resolver h S hS, wfO_google_golang_org_grpc_internal_resolver_passthrough h S hS, wfO_google_golang_org_grpc_internal_resolver_unix h S hS, wfO_google_golang_org_grpc_resolver_dns h S hS, wfO_google_golang_org_grpc_encoding h S hS, wfO_google_golang_org_grpc_encoding_proto h S hS, wfO_google_golang_org_grpc_mem h S hS, wfO_net h S hS, wfO_google_golang_org_grpc_channelz h S hS, wfO_google_golang_org_grpc_credentials h S hS, wfO_google_golang_org_grpc_credentials_insecure h S hS, wfO_google_golang_org_grpc_internal_backoff h S hS, wfO_google_golang_org_grpc_internal_binarylog h S hS, wfO_google_golang_org_grpc_stats h S hS, wfO_os h S hS, wfO_google_golang_org_grpc_internal_transport_networktype h S hS, wfO_google_golang_org_grpc_serviceconfig h S hS, wfO_encoding_base64 h S hS, wfO_strconv h S hS, wfO_unicode_utf8 h S hS, wfO_google_golang_org_grpc_metadata h S hS, wfO_encoding_binary h S hS, wfO_google_golang_org_grpc_internal_grpcutil h S hS, wfO_google_golang_org_grpc_internal_metadata h S hS, wfO_google_golang_org_grpc_internal_status h S hS, wfO_google_golang_org_grpc_peer h S hS, wfO_google_golang_org_protobuf_proto h S hS, wfO_compress_gzip h S hS, wfO_google_golang_org_grpc_grpclog h S hS, wfO_google_golang_org_grpc_internal_grpcsync h S hS, wfO_google_golang_org_grpc_internal_stats h S hS, wfO_google_golang_org_grpc_tap h S hS, wfO_google_golang_org_grpc_internal_serviceconfig h S hS, wfO_sync_atomic h S hS, wfO_bytes h S hS, True.intro⟩

theorem wfO_github_com_go_redis_redis_v8 {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.go_redis.redis.v8 (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.go_redis.redis.v8 ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_go_redis_redis_v8) True.intro

theorem wfO_encoding_gob {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.encoding.gob (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.encoding.gob ∉ ownedPkgs) (hS _ hm))).trans
    h.e_encoding_gob) True.intro

theorem wfO_raxos_common {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.raxos.common (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.raxos.common ∉ ownedPkgs) (hS _ hm))).trans
    h.e_raxos_common) ⟨wfO_bytes h S hS, wfO_encoding_gob h S hS, wfO_raxos_proto h S hS, wfO_time h S hS, True.intro⟩

theorem wfO_raxos_replica_src {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.raxos.replica.src (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.raxos.replica.src ∉ ownedPkgs) (hS _ hm))).trans
    h.e_raxos_replica_src) ⟨wfO_fmt h S hS, wfO_log h S hS, wfO_os h S hS, wfO_raxos_proto_client h S hS, wfO_strconv h S hS, wfO_sync h S hS, wfO_context h S hS, wfO_google_golang_org_protobuf_reflect_protoreflect h S hS, wfO_google_golang_org_protobuf_runtime_protoimpl h S hS, wfO_reflect h S hS, wfO_google_golang_org_grpc h S hS, wfO_google_golang_org_grpc_codes h S hS, wfO_google_golang_org_grpc_status h S hS, wfO_github_com_go_redis_redis_v8 h S hS, wfO_models_lab_pbcodec h S hS, wfO_sync_atomic h S hS, wfO_math_rand h S hS, wfO_time h S hS, wfO_bufio h S hS, wfO_net h S hS, wfO_raxos_common h S hS, wfO_raxos_configuration h S hS, wfO_sort h S hS, wfO_strings h S hS, wfO_encoding_binary h S hS, wfO_io h S hS, wfO_raxos_proto h S hS, True.intro⟩

end table

end raxos.examples.quepaxanet
end Perennial
