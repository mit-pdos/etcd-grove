/- Lean-first (no Rocq counterpart).

# swiftpaxos: the package facts of its machines' first initialization

The tables of a machine's boot (written by `etc/gen-driver-boottable.py` from `swiftnet`'s
`PkgTable.lean`: every machine runs `swiftnet`'s initialization, then its entry point): generic in a
program's table `G` that gives every package of `swiftnet`'s import closure its `isPkgInit`
(`BootG G`), the facts at `G` (`wf_*`) and, for the packages whose closure avoids the owned packages
(`ownedPkgs`: those whose first initialization the boot proves, `swiftnet`, `swift`, concurrent-map,
`client`: `BootLinked.lean`; and net/rpc's and net/http's, `RpcFirstInit`), at `gOff S G` for `S` a
sub-list of `ownedPkgs` (`wfO_*`): the table in which the packages of `S` are not initialized yet.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.PkgTable

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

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
  [pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet, pkg_id.github_com.imdea_software.swiftpaxos.swift, pkg_id.github_com.orcaman.concurrent_map, pkg_id.github_com.imdea_software.swiftpaxos.client, pkg_id.net.rpc, pkg_id.net.http]

/-- A program's table gives every package of `swiftnet`'s import closure its fact. -/
structure BootG (G : GoString → IProp GF) : Prop where
  e_internal_abi : G pkg_id.internal.abi = isPkgInit (PROP := IProp GF) pkg_id.internal.abi
  e_unsafe : G pkg_id.«unsafe» = isPkgInit (PROP := IProp GF) pkg_id.«unsafe»
  e_internal_gomodel : G pkg_id.internal.gomodel = isPkgInit (PROP := IProp GF) pkg_id.internal.gomodel
  e_internal_reflectcore : G pkg_id.internal.reflectcore = isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore
  e_internal_reflectlite : G pkg_id.internal.reflectlite = isPkgInit (PROP := IProp GF) pkg_id.internal.reflectlite
  e_errors : G pkg_id.errors = isPkgInit (PROP := IProp GF) pkg_id.errors
  e_internal_bytealg : G pkg_id.internal.bytealg = isPkgInit (PROP := IProp GF) pkg_id.internal.bytealg
  e_internal_stringslite : G pkg_id.internal.stringslite = isPkgInit (PROP := IProp GF) pkg_id.internal.stringslite
  e_math_bits : G pkg_id.math.bits = isPkgInit (PROP := IProp GF) pkg_id.math.bits
  e_internal_strconv : G pkg_id.internal.strconv = isPkgInit (PROP := IProp GF) pkg_id.internal.strconv
  e_unicode_utf8 : G pkg_id.unicode.utf8 = isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8
  e_strconv : G pkg_id.strconv = isPkgInit (PROP := IProp GF) pkg_id.strconv
  e_cmp : G pkg_id.cmp = isPkgInit (PROP := IProp GF) pkg_id.cmp
  e_iter : G pkg_id.iter = isPkgInit (PROP := IProp GF) pkg_id.iter
  e_reflect : G pkg_id.reflect = isPkgInit (PROP := IProp GF) pkg_id.reflect
  e_slices : G pkg_id.slices = isPkgInit (PROP := IProp GF) pkg_id.slices
  e_internal_fmtsort : G pkg_id.internal.fmtsort = isPkgInit (PROP := IProp GF) pkg_id.internal.fmtsort
  e_sync_atomic : G pkg_id.sync.atomic = isPkgInit (PROP := IProp GF) pkg_id.sync.atomic
  e_internal_race : G pkg_id.internal.race = isPkgInit (PROP := IProp GF) pkg_id.internal.race
  e_internal_sync : G pkg_id.internal.sync = isPkgInit (PROP := IProp GF) pkg_id.internal.sync
  e_internal_synctest : G pkg_id.internal.synctest = isPkgInit (PROP := IProp GF) pkg_id.internal.synctest
  e_sync : G pkg_id.sync = isPkgInit (PROP := IProp GF) pkg_id.sync
  e_io : G pkg_id.io = isPkgInit (PROP := IProp GF) pkg_id.io
  e_fmt : G pkg_id.fmt = isPkgInit (PROP := IProp GF) pkg_id.fmt
  e_unicode : G pkg_id.unicode = isPkgInit (PROP := IProp GF) pkg_id.unicode
  e_strings : G pkg_id.strings = isPkgInit (PROP := IProp GF) pkg_id.strings
  e_github_com_mit_pdos_etcd_grove_examples_lib_scw : G pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw = isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw
  e_bytes : G pkg_id.bytes = isPkgInit (PROP := IProp GF) pkg_id.bytes
  e_bufio : G pkg_id.bufio = isPkgInit (PROP := IProp GF) pkg_id.bufio
  e_math : G pkg_id.math = isPkgInit (PROP := IProp GF) pkg_id.math
  e_encoding_binary : G pkg_id.encoding.binary = isPkgInit (PROP := IProp GF) pkg_id.encoding.binary
  e_encoding_hex : G pkg_id.encoding.hex = isPkgInit (PROP := IProp GF) pkg_id.encoding.hex
  e_time : G pkg_id.time = isPkgInit (PROP := IProp GF) pkg_id.time
  e_sort : G pkg_id.sort = isPkgInit (PROP := IProp GF) pkg_id.sort
  e_github_com_emirpasic_gods_utils : G pkg_id.github_com.emirpasic.gods.utils = isPkgInit (PROP := IProp GF) pkg_id.github_com.emirpasic.gods.utils
  e_github_com_emirpasic_gods_containers : G pkg_id.github_com.emirpasic.gods.containers = isPkgInit (PROP := IProp GF) pkg_id.github_com.emirpasic.gods.containers
  e_github_com_emirpasic_gods_trees : G pkg_id.github_com.emirpasic.gods.trees = isPkgInit (PROP := IProp GF) pkg_id.github_com.emirpasic.gods.trees
  e_encoding_json : G pkg_id.encoding.json = isPkgInit (PROP := IProp GF) pkg_id.encoding.json
  e_github_com_emirpasic_gods_trees_redblacktree : G pkg_id.github_com.emirpasic.gods.trees.redblacktree = isPkgInit (PROP := IProp GF) pkg_id.github_com.emirpasic.gods.trees.redblacktree
  e_github_com_emirpasic_gods_maps : G pkg_id.github_com.emirpasic.gods.maps = isPkgInit (PROP := IProp GF) pkg_id.github_com.emirpasic.gods.maps
  e_github_com_emirpasic_gods_maps_treemap : G pkg_id.github_com.emirpasic.gods.maps.treemap = isPkgInit (PROP := IProp GF) pkg_id.github_com.emirpasic.gods.maps.treemap
  e_github_com_imdea_software_swiftpaxos_state : G pkg_id.github_com.imdea_software.swiftpaxos.state = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.state
  e_internal_byteorder : G pkg_id.internal.byteorder = isPkgInit (PROP := IProp GF) pkg_id.internal.byteorder
  e_unique : G pkg_id.unique = isPkgInit (PROP := IProp GF) pkg_id.unique
  e_net_netip : G pkg_id.net.netip = isPkgInit (PROP := IProp GF) pkg_id.net.netip
  e_context : G pkg_id.context = isPkgInit (PROP := IProp GF) pkg_id.context
  e_internal_filepathlite : G pkg_id.internal.filepathlite = isPkgInit (PROP := IProp GF) pkg_id.internal.filepathlite
  e_internal_oserror : G pkg_id.internal.oserror = isPkgInit (PROP := IProp GF) pkg_id.internal.oserror
  e_io_fs : G pkg_id.io.fs = isPkgInit (PROP := IProp GF) pkg_id.io.fs
  e_syscall : G pkg_id.syscall = isPkgInit (PROP := IProp GF) pkg_id.syscall
  e_internal_testlog : G pkg_id.internal.testlog = isPkgInit (PROP := IProp GF) pkg_id.internal.testlog
  e_internal_syscall_unix : G pkg_id.internal.syscall.unix = isPkgInit (PROP := IProp GF) pkg_id.internal.syscall.unix
  e_internal_poll : G pkg_id.internal.poll = isPkgInit (PROP := IProp GF) pkg_id.internal.poll
  e_os : G pkg_id.os = isPkgInit (PROP := IProp GF) pkg_id.os
  e_net : G pkg_id.net = isPkgInit (PROP := IProp GF) pkg_id.net
  e_github_com_imdea_software_swiftpaxos_replica_defs : G pkg_id.github_com.imdea_software.swiftpaxos.replica.defs = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.replica.defs
  e_log : G pkg_id.log = isPkgInit (PROP := IProp GF) pkg_id.log
  e_crypto_tls : G pkg_id.crypto.tls = isPkgInit (PROP := IProp GF) pkg_id.crypto.tls
  e_net_http_internal_ascii : G pkg_id.net.http.internal.ascii = isPkgInit (PROP := IProp GF) pkg_id.net.http.internal.ascii
  e_internal_godebug : G pkg_id.internal.godebug = isPkgInit (PROP := IProp GF) pkg_id.internal.godebug
  e_net_url : G pkg_id.net.url = isPkgInit (PROP := IProp GF) pkg_id.net.url
  e_vendor_golang_org_x_net_http_httpguts : G pkg_id.vendor.golang_org.x.net.http.httpguts = isPkgInit (PROP := IProp GF) pkg_id.vendor.golang_org.x.net.http.httpguts
  e_net_textproto : G pkg_id.net.textproto = isPkgInit (PROP := IProp GF) pkg_id.net.textproto
  e_mime_multipart : G pkg_id.mime.multipart = isPkgInit (PROP := IProp GF) pkg_id.mime.multipart
  e_net_http_internal : G pkg_id.net.http.internal = isPkgInit (PROP := IProp GF) pkg_id.net.http.internal
  e_path : G pkg_id.path = isPkgInit (PROP := IProp GF) pkg_id.path
  e_maps : G pkg_id.maps = isPkgInit (PROP := IProp GF) pkg_id.maps
  e_internal_runtime_sys : G pkg_id.internal.runtime.sys = isPkgInit (PROP := IProp GF) pkg_id.internal.runtime.sys
  e_internal_runtime_atomic : G pkg_id.internal.runtime.atomic = isPkgInit (PROP := IProp GF) pkg_id.internal.runtime.atomic
  e_runtime : G pkg_id.runtime = isPkgInit (PROP := IProp GF) pkg_id.runtime
  e_net_http : G pkg_id.net.http = isPkgInit (PROP := IProp GF) pkg_id.net.http
  e_go_token : G pkg_id.go.token = isPkgInit (PROP := IProp GF) pkg_id.go.token
  e_net_rpc : G pkg_id.net.rpc = isPkgInit (PROP := IProp GF) pkg_id.net.rpc
  e_github_com_imdea_software_swiftpaxos_config : G pkg_id.github_com.imdea_software.swiftpaxos.config = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.config
  e_github_com_imdea_software_swiftpaxos_dlog : G pkg_id.github_com.imdea_software.swiftpaxos.dlog = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.dlog
  e_github_com_imdea_software_swiftpaxos_master : G pkg_id.github_com.imdea_software.swiftpaxos.master = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.master
  e_github_com_imdea_software_swiftpaxos_rpc : G pkg_id.github_com.imdea_software.swiftpaxos.rpc = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.rpc
  e_math_rand : G pkg_id.math.rand = isPkgInit (PROP := IProp GF) pkg_id.math.rand
  e_crypto_internal_boring_sig : G pkg_id.crypto.internal.boring.sig = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.boring.sig
  e_hash : G pkg_id.hash = isPkgInit (PROP := IProp GF) pkg_id.hash
  e_crypto_internal_boring : G pkg_id.crypto.internal.boring = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.boring
  e_crypto_internal_fips140deps_godebug : G pkg_id.crypto.internal.fips140deps.godebug = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140deps.godebug
  e_crypto_internal_fips140 : G pkg_id.crypto.internal.fips140 = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140
  e_crypto_internal_sysrand : G pkg_id.crypto.internal.sysrand = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.sysrand
  e_crypto_internal_fips140_drbg : G pkg_id.crypto.internal.fips140.drbg = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140.drbg
  e_crypto_internal_rand : G pkg_id.crypto.internal.rand = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.rand
  e_math_big : G pkg_id.math.big = isPkgInit (PROP := IProp GF) pkg_id.math.big
  e_crypto_rand : G pkg_id.crypto.rand = isPkgInit (PROP := IProp GF) pkg_id.crypto.rand
  e_github_com_google_uuid : G pkg_id.github_com.google.uuid = isPkgInit (PROP := IProp GF) pkg_id.github_com.google.uuid
  e_github_com_goose_lang_primitive : G pkg_id.github_com.goose_lang.primitive = isPkgInit (PROP := IProp GF) pkg_id.github_com.goose_lang.primitive
  e_github_com_imdea_software_swiftpaxos_client : G pkg_id.github_com.imdea_software.swiftpaxos.client = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.client
  e_github_com_imdea_software_swiftpaxos_replica : G pkg_id.github_com.imdea_software.swiftpaxos.replica = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.replica
  e_encoding_gob : G pkg_id.encoding.gob = isPkgInit (PROP := IProp GF) pkg_id.encoding.gob
  e_crypto_internal_fips140deps_byteorder : G pkg_id.crypto.internal.fips140deps.byteorder = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140deps.byteorder
  e_crypto_internal_fips140_sha256 : G pkg_id.crypto.internal.fips140.sha256 = isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140.sha256
  e_crypto_sha256 : G pkg_id.crypto.sha256 = isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256
  e_github_com_orcaman_concurrent_map : G pkg_id.github_com.orcaman.concurrent_map = isPkgInit (PROP := IProp GF) pkg_id.github_com.orcaman.concurrent_map
  e_os_signal : G pkg_id.os.signal = isPkgInit (PROP := IProp GF) pkg_id.os.signal
  e_github_com_imdea_software_swiftpaxos_hook : G pkg_id.github_com.imdea_software.swiftpaxos.hook = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.hook
  e_github_com_imdea_software_swiftpaxos_swift : G pkg_id.github_com.imdea_software.swiftpaxos.swift = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.swift
  e_github_com_anishathalye_porcupine : G pkg_id.github_com.anishathalye.porcupine = isPkgInit (PROP := IProp GF) pkg_id.github_com.anishathalye.porcupine
  e_github_com_mit_pdos_etcd_grove_examples_lib_lintest : G pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest = isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest
  e_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient : G pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient = isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient
  e_github_com_mit_pdos_etcd_grove_examples_lib_remote : G pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote = isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote
  e_github_com_imdea_software_swiftpaxos_examples_swiftnet : G pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet = isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

theorem wf_internal_abi {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.abi G :=
  And.intro h.e_internal_abi True.intro

theorem wf_unsafe {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.«unsafe» G :=
  And.intro h.e_unsafe True.intro

theorem wf_internal_gomodel {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.gomodel G :=
  And.intro h.e_internal_gomodel ⟨wf_unsafe h, True.intro⟩

theorem wf_internal_reflectcore {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.reflectcore G :=
  And.intro h.e_internal_reflectcore True.intro

theorem wf_internal_reflectlite {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.reflectlite G :=
  And.intro h.e_internal_reflectlite ⟨wf_internal_abi h, wf_internal_gomodel h, wf_internal_reflectcore h, True.intro⟩

theorem wf_errors {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.errors G :=
  And.intro h.e_errors ⟨wf_internal_reflectlite h, True.intro⟩

theorem wf_internal_bytealg {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.bytealg G :=
  And.intro h.e_internal_bytealg ⟨wf_internal_gomodel h, True.intro⟩

theorem wf_internal_stringslite {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.stringslite G :=
  And.intro h.e_internal_stringslite ⟨wf_internal_bytealg h, True.intro⟩

theorem wf_math_bits {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.math.bits G :=
  And.intro h.e_math_bits ⟨wf_unsafe h, True.intro⟩

theorem wf_internal_strconv {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.strconv G :=
  And.intro h.e_internal_strconv ⟨wf_math_bits h, True.intro⟩

theorem wf_unicode_utf8 {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.unicode.utf8 G :=
  And.intro h.e_unicode_utf8 True.intro

theorem wf_strconv {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.strconv G :=
  And.intro h.e_strconv ⟨wf_errors h, wf_internal_strconv h, wf_internal_stringslite h, wf_unicode_utf8 h, True.intro⟩

theorem wf_cmp {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.cmp G :=
  And.intro h.e_cmp True.intro

theorem wf_iter {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.iter G :=
  And.intro h.e_iter True.intro

theorem wf_reflect {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.reflect G :=
  And.intro h.e_reflect ⟨wf_internal_gomodel h, wf_internal_reflectcore h, wf_unsafe h, wf_iter h, wf_strconv h, True.intro⟩

theorem wf_slices {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.slices G :=
  And.intro h.e_slices ⟨wf_cmp h, wf_iter h, wf_math_bits h, True.intro⟩

theorem wf_internal_fmtsort {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.fmtsort G :=
  And.intro h.e_internal_fmtsort ⟨wf_internal_gomodel h, wf_cmp h, wf_reflect h, wf_slices h, True.intro⟩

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

theorem wf_fmt {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.fmt G :=
  And.intro h.e_fmt ⟨wf_errors h, wf_internal_stringslite h, wf_strconv h, wf_unicode_utf8 h, wf_internal_fmtsort h, wf_io h, wf_reflect h, wf_sync h, wf_internal_gomodel h, True.intro⟩

theorem wf_unicode {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.unicode G :=
  And.intro h.e_unicode True.intro

theorem wf_strings {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.strings G :=
  And.intro h.e_strings ⟨wf_internal_gomodel h, wf_internal_bytealg h, wf_unicode_utf8 h, wf_internal_stringslite h, wf_unicode h, wf_io h, wf_sync h, True.intro⟩

theorem wf_github_com_mit_pdos_etcd_grove_examples_lib_scw {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw G :=
  And.intro h.e_github_com_mit_pdos_etcd_grove_examples_lib_scw True.intro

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

theorem wf_encoding_hex {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.encoding.hex G :=
  And.intro h.e_encoding_hex ⟨wf_errors h, True.intro⟩

theorem wf_time {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.time G :=
  And.intro h.e_time ⟨wf_errors h, wf_internal_gomodel h, wf_sync_atomic h, True.intro⟩

theorem wf_sort {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.sort G :=
  And.intro h.e_sort ⟨wf_internal_reflectlite h, wf_math_bits h, wf_slices h, True.intro⟩

theorem wf_github_com_emirpasic_gods_utils {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.utils G :=
  And.intro h.e_github_com_emirpasic_gods_utils ⟨wf_time h, wf_sort h, wf_fmt h, wf_strconv h, True.intro⟩

theorem wf_github_com_emirpasic_gods_containers {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.containers G :=
  And.intro h.e_github_com_emirpasic_gods_containers ⟨wf_github_com_emirpasic_gods_utils h, True.intro⟩

theorem wf_github_com_emirpasic_gods_trees {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.trees G :=
  And.intro h.e_github_com_emirpasic_gods_trees ⟨wf_github_com_emirpasic_gods_containers h, True.intro⟩

theorem wf_encoding_json {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.encoding.json G :=
  And.intro h.e_encoding_json ⟨wf_reflect h, wf_sync h, wf_io h, True.intro⟩

theorem wf_github_com_emirpasic_gods_trees_redblacktree {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.trees.redblacktree G :=
  And.intro h.e_github_com_emirpasic_gods_trees_redblacktree ⟨wf_github_com_emirpasic_gods_containers h, wf_fmt h, wf_github_com_emirpasic_gods_trees h, wf_github_com_emirpasic_gods_utils h, wf_encoding_json h, True.intro⟩

theorem wf_github_com_emirpasic_gods_maps {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.maps G :=
  And.intro h.e_github_com_emirpasic_gods_maps ⟨wf_github_com_emirpasic_gods_containers h, True.intro⟩

theorem wf_github_com_emirpasic_gods_maps_treemap {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.maps.treemap G :=
  And.intro h.e_github_com_emirpasic_gods_maps_treemap ⟨wf_github_com_emirpasic_gods_containers h, wf_github_com_emirpasic_gods_trees_redblacktree h, wf_fmt h, wf_github_com_emirpasic_gods_maps h, wf_github_com_emirpasic_gods_utils h, wf_strings h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_state {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.state G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_state ⟨wf_encoding_binary h, wf_encoding_hex h, wf_fmt h, wf_io h, wf_strconv h, wf_sync h, wf_github_com_emirpasic_gods_maps_treemap h, True.intro⟩

theorem wf_internal_byteorder {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.byteorder G :=
  And.intro h.e_internal_byteorder True.intro

theorem wf_unique {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.unique G :=
  And.intro h.e_unique ⟨wf_sync h, True.intro⟩

theorem wf_net_netip {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.netip G :=
  And.intro h.e_net_netip ⟨wf_internal_bytealg h, wf_internal_byteorder h, wf_strconv h, wf_unique h, True.intro⟩

theorem wf_context {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.context G :=
  And.intro h.e_context ⟨wf_errors h, wf_internal_reflectlite h, wf_sync h, wf_sync_atomic h, wf_time h, True.intro⟩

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

theorem wf_github_com_imdea_software_swiftpaxos_replica_defs {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.replica.defs G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_replica_defs ⟨wf_bufio h, wf_io h, wf_sync h, wf_github_com_imdea_software_swiftpaxos_state h, wf_net h, wf_os h, wf_strings h, wf_time h, True.intro⟩

theorem wf_log {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.log G :=
  And.intro h.e_log ⟨wf_io h, wf_sync h, wf_sync_atomic h, True.intro⟩

theorem wf_crypto_tls {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.tls G :=
  And.intro h.e_crypto_tls True.intro

theorem wf_net_http_internal_ascii {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.http.internal.ascii G :=
  And.intro h.e_net_http_internal_ascii True.intro

theorem wf_internal_godebug {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.godebug G :=
  And.intro h.e_internal_godebug ⟨wf_internal_gomodel h, wf_syscall h, True.intro⟩

theorem wf_net_url {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.url G :=
  And.intro h.e_net_url ⟨wf_errors h, wf_fmt h, wf_internal_godebug h, wf_net_netip h, wf_strconv h, wf_strings h, True.intro⟩

theorem wf_vendor_golang_org_x_net_http_httpguts {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.vendor.golang_org.x.net.http.httpguts G :=
  And.intro h.e_vendor_golang_org_x_net_http_httpguts True.intro

theorem wf_net_textproto {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.textproto G :=
  And.intro h.e_net_textproto ⟨wf_sync h, True.intro⟩

theorem wf_mime_multipart {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.mime.multipart G :=
  And.intro h.e_mime_multipart ⟨wf_net_textproto h, True.intro⟩

theorem wf_net_http_internal {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.http.internal G :=
  And.intro h.e_net_http_internal ⟨wf_bufio h, wf_errors h, wf_fmt h, wf_io h, True.intro⟩

theorem wf_path {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.path G :=
  And.intro h.e_path ⟨wf_errors h, wf_internal_bytealg h, True.intro⟩

theorem wf_maps {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.maps G :=
  And.intro h.e_maps ⟨wf_iter h, True.intro⟩

theorem wf_internal_runtime_sys {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.runtime.sys G :=
  And.intro h.e_internal_runtime_sys True.intro

theorem wf_internal_runtime_atomic {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.internal.runtime.atomic G :=
  And.intro h.e_internal_runtime_atomic True.intro

theorem wf_runtime {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.runtime G :=
  And.intro h.e_runtime ⟨wf_internal_runtime_sys h, wf_internal_runtime_atomic h, wf_internal_gomodel h, True.intro⟩

theorem wf_net_http {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.http G :=
  And.intro h.e_net_http ⟨wf_context h, wf_crypto_tls h, wf_errors h, wf_fmt h, wf_io h, wf_log h, wf_net_http_internal_ascii h, wf_net_url h, wf_slices h, wf_strings h, wf_sync h, wf_sync_atomic h, wf_time h, wf_vendor_golang_org_x_net_http_httpguts h, wf_net h, wf_mime_multipart h, wf_net_textproto h, wf_strconv h, wf_math h, wf_net_http_internal h, wf_path h, wf_sort h, wf_bufio h, wf_maps h, wf_runtime h, True.intro⟩

theorem wf_go_token {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.go.token G :=
  And.intro h.e_go_token ⟨wf_internal_gomodel h, True.intro⟩

theorem wf_net_rpc {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.net.rpc G :=
  And.intro h.e_net_rpc ⟨wf_bufio h, wf_errors h, wf_io h, wf_log h, wf_net h, wf_net_http h, wf_sync h, wf_go_token h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_config {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.config G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_config ⟨wf_bufio h, wf_fmt h, wf_os h, wf_strconv h, wf_strings h, wf_time h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_dlog {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.dlog G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_dlog ⟨wf_log h, wf_os h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_master {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.master G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_master ⟨wf_errors h, wf_fmt h, wf_net h, wf_net_http h, wf_net_rpc h, wf_sync h, wf_time h, wf_github_com_imdea_software_swiftpaxos_config h, wf_github_com_imdea_software_swiftpaxos_dlog h, wf_github_com_imdea_software_swiftpaxos_replica_defs h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_rpc {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.rpc G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_rpc ⟨wf_io h, True.intro⟩

theorem wf_math_rand {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.math.rand G :=
  And.intro h.e_math_rand ⟨wf_sync h, wf_sync_atomic h, True.intro⟩

theorem wf_crypto_internal_boring_sig {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.boring.sig G :=
  And.intro h.e_crypto_internal_boring_sig True.intro

theorem wf_hash {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.hash G :=
  And.intro h.e_hash ⟨wf_io h, True.intro⟩

theorem wf_crypto_internal_boring {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.boring G :=
  And.intro h.e_crypto_internal_boring ⟨wf_crypto_internal_boring_sig h, wf_hash h, True.intro⟩

theorem wf_crypto_internal_fips140deps_godebug {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.fips140deps.godebug G :=
  And.intro h.e_crypto_internal_fips140deps_godebug True.intro

theorem wf_crypto_internal_fips140 {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.fips140 G :=
  And.intro h.e_crypto_internal_fips140 ⟨wf_crypto_internal_fips140deps_godebug h, wf_strings h, True.intro⟩

theorem wf_crypto_internal_sysrand {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.sysrand G :=
  And.intro h.e_crypto_internal_sysrand ⟨wf_internal_gomodel h, True.intro⟩

theorem wf_crypto_internal_fips140_drbg {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.fips140.drbg G :=
  And.intro h.e_crypto_internal_fips140_drbg ⟨wf_bytes h, wf_crypto_internal_fips140 h, wf_errors h, wf_crypto_internal_sysrand h, wf_io h, wf_sync h, wf_sync_atomic h, True.intro⟩

theorem wf_crypto_internal_rand {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.rand G :=
  And.intro h.e_crypto_internal_rand ⟨wf_crypto_internal_boring h, wf_crypto_internal_fips140_drbg h, wf_io h, True.intro⟩

theorem wf_math_big {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.math.big G :=
  And.intro h.e_math_big ⟨wf_math_bits h, wf_fmt h, wf_math h, wf_strings h, wf_errors h, wf_internal_byteorder h, wf_bytes h, wf_math_rand h, wf_slices h, wf_sync h, True.intro⟩

theorem wf_crypto_rand {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.rand G :=
  And.intro h.e_crypto_rand ⟨wf_crypto_internal_boring h, wf_crypto_internal_fips140_drbg h, wf_crypto_internal_rand h, wf_io h, wf_math_big h, True.intro⟩

theorem wf_github_com_google_uuid {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.google.uuid G :=
  And.intro h.e_github_com_google_uuid ⟨wf_encoding_binary h, wf_sync h, wf_time h, wf_io h, wf_crypto_rand h, True.intro⟩

theorem wf_github_com_goose_lang_primitive {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.goose_lang.primitive G :=
  And.intro h.e_github_com_goose_lang_primitive True.intro

theorem wf_github_com_imdea_software_swiftpaxos_client {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.client G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_client ⟨wf_errors h, wf_math_rand h, wf_net h, wf_sync h, wf_time h, wf_github_com_google_uuid h, wf_github_com_imdea_software_swiftpaxos_replica_defs h, wf_github_com_imdea_software_swiftpaxos_state h, wf_bufio h, wf_encoding_binary h, wf_fmt h, wf_net_rpc h, wf_strings h, wf_github_com_imdea_software_swiftpaxos_dlog h, wf_github_com_imdea_software_swiftpaxos_rpc h, wf_github_com_goose_lang_primitive h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_replica {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.replica G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_replica ⟨wf_bufio h, wf_errors h, wf_os h, wf_sort h, wf_strings h, wf_encoding_binary h, wf_encoding_json h, wf_io h, wf_math h, wf_net h, wf_sync h, wf_time h, wf_github_com_imdea_software_swiftpaxos_config h, wf_github_com_imdea_software_swiftpaxos_dlog h, wf_github_com_imdea_software_swiftpaxos_replica_defs h, wf_github_com_imdea_software_swiftpaxos_rpc h, wf_github_com_imdea_software_swiftpaxos_state h, True.intro⟩

theorem wf_encoding_gob {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.encoding.gob G :=
  And.intro h.e_encoding_gob True.intro

theorem wf_crypto_internal_fips140deps_byteorder {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.fips140deps.byteorder G :=
  And.intro h.e_crypto_internal_fips140deps_byteorder ⟨wf_internal_byteorder h, True.intro⟩

theorem wf_crypto_internal_fips140_sha256 {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.internal.fips140.sha256 G :=
  And.intro h.e_crypto_internal_fips140_sha256 ⟨wf_bytes h, wf_crypto_internal_fips140 h, wf_errors h, wf_crypto_internal_fips140deps_byteorder h, wf_hash h, wf_math_bits h, True.intro⟩

theorem wf_crypto_sha256 {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.crypto.sha256 G :=
  And.intro h.e_crypto_sha256 ⟨wf_crypto_internal_boring h, wf_crypto_internal_fips140_sha256 h, wf_hash h, True.intro⟩

theorem wf_github_com_orcaman_concurrent_map {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.orcaman.concurrent_map G :=
  And.intro h.e_github_com_orcaman_concurrent_map ⟨wf_encoding_json h, wf_sync h, True.intro⟩

theorem wf_os_signal {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.os.signal G :=
  And.intro h.e_os_signal ⟨wf_os h, wf_sync h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_hook {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.hook G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_hook ⟨wf_os h, wf_os_signal h, wf_syscall h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_swift {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.swift G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_swift ⟨wf_github_com_imdea_software_swiftpaxos_rpc h, wf_github_com_imdea_software_swiftpaxos_client h, wf_github_com_imdea_software_swiftpaxos_replica h, wf_github_com_imdea_software_swiftpaxos_replica_defs h, wf_github_com_imdea_software_swiftpaxos_state h, wf_bufio h, wf_encoding_gob h, wf_fmt h, wf_io h, wf_sync h, wf_time h, wf_bytes h, wf_crypto_sha256 h, wf_slices h, wf_encoding_binary h, wf_log h, wf_github_com_orcaman_concurrent_map h, wf_sync_atomic h, wf_github_com_imdea_software_swiftpaxos_config h, wf_github_com_imdea_software_swiftpaxos_dlog h, wf_github_com_imdea_software_swiftpaxos_hook h, wf_errors h, True.intro⟩

theorem wf_github_com_anishathalye_porcupine {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.anishathalye.porcupine G :=
  And.intro h.e_github_com_anishathalye_porcupine ⟨wf_context h, wf_sort h, wf_time h, wf_fmt h, wf_strings h, True.intro⟩

theorem wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest G :=
  And.intro h.e_github_com_mit_pdos_etcd_grove_examples_lib_lintest ⟨wf_sync h, wf_sync_atomic h, wf_time h, wf_github_com_anishathalye_porcupine h, True.intro⟩

theorem wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient G :=
  And.intro h.e_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient ⟨wf_sync h, wf_time h, wf_github_com_anishathalye_porcupine h, wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest h, True.intro⟩

theorem wf_github_com_mit_pdos_etcd_grove_examples_lib_remote {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote G :=
  And.intro h.e_github_com_mit_pdos_etcd_grove_examples_lib_remote ⟨wf_net h, wf_time h, wf_github_com_anishathalye_porcupine h, wf_github_com_goose_lang_primitive h, wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest h, wf_github_com_mit_pdos_etcd_grove_examples_lib_lintest_perclient h, True.intro⟩

theorem wf_github_com_imdea_software_swiftpaxos_examples_swiftnet {G : GoString → IProp GF} (h : BootG G) :
    GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet G :=
  And.intro h.e_github_com_imdea_software_swiftpaxos_examples_swiftnet ⟨wf_fmt h, wf_strings h, wf_github_com_mit_pdos_etcd_grove_examples_lib_scw h, wf_errors h, wf_github_com_imdea_software_swiftpaxos_replica_defs h, wf_net_rpc h, wf_github_com_imdea_software_swiftpaxos_master h, wf_github_com_imdea_software_swiftpaxos_swift h, wf_io h, wf_log h, wf_math_rand h, wf_net h, wf_net_http h, wf_sync h, wf_sync_atomic h, wf_time h, wf_github_com_anishathalye_porcupine h, wf_github_com_goose_lang_primitive h, wf_github_com_imdea_software_swiftpaxos_client h, wf_github_com_imdea_software_swiftpaxos_config h, wf_github_com_imdea_software_swiftpaxos_dlog h, wf_github_com_mit_pdos_etcd_grove_examples_lib_remote h, True.intro⟩

theorem wfO_internal_abi {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.abi (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.abi ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_abi) True.intro

theorem wfO_unsafe {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.«unsafe» (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.«unsafe» ∉ ownedPkgs) (hS _ hm))).trans
    h.e_unsafe) True.intro

theorem wfO_internal_gomodel {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.gomodel (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.gomodel ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_gomodel) ⟨wfO_unsafe h S hS, True.intro⟩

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

theorem wfO_internal_bytealg {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.bytealg (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.bytealg ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_bytealg) ⟨wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_internal_stringslite {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.stringslite (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.stringslite ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_stringslite) ⟨wfO_internal_bytealg h S hS, True.intro⟩

theorem wfO_math_bits {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.math.bits (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.math.bits ∉ ownedPkgs) (hS _ hm))).trans
    h.e_math_bits) ⟨wfO_unsafe h S hS, True.intro⟩

theorem wfO_internal_strconv {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.strconv (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.strconv ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_strconv) ⟨wfO_math_bits h S hS, True.intro⟩

theorem wfO_unicode_utf8 {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.unicode.utf8 (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.unicode.utf8 ∉ ownedPkgs) (hS _ hm))).trans
    h.e_unicode_utf8) True.intro

theorem wfO_strconv {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.strconv (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.strconv ∉ ownedPkgs) (hS _ hm))).trans
    h.e_strconv) ⟨wfO_errors h S hS, wfO_internal_strconv h S hS, wfO_internal_stringslite h S hS, wfO_unicode_utf8 h S hS, True.intro⟩

theorem wfO_cmp {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.cmp (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.cmp ∉ ownedPkgs) (hS _ hm))).trans
    h.e_cmp) True.intro

theorem wfO_iter {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.iter (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.iter ∉ ownedPkgs) (hS _ hm))).trans
    h.e_iter) True.intro

theorem wfO_reflect {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.reflect (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.reflect ∉ ownedPkgs) (hS _ hm))).trans
    h.e_reflect) ⟨wfO_internal_gomodel h S hS, wfO_internal_reflectcore h S hS, wfO_unsafe h S hS, wfO_iter h S hS, wfO_strconv h S hS, True.intro⟩

theorem wfO_slices {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.slices (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.slices ∉ ownedPkgs) (hS _ hm))).trans
    h.e_slices) ⟨wfO_cmp h S hS, wfO_iter h S hS, wfO_math_bits h S hS, True.intro⟩

theorem wfO_internal_fmtsort {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.fmtsort (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.fmtsort ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_fmtsort) ⟨wfO_internal_gomodel h S hS, wfO_cmp h S hS, wfO_reflect h S hS, wfO_slices h S hS, True.intro⟩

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

theorem wfO_fmt {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.fmt (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.fmt ∉ ownedPkgs) (hS _ hm))).trans
    h.e_fmt) ⟨wfO_errors h S hS, wfO_internal_stringslite h S hS, wfO_strconv h S hS, wfO_unicode_utf8 h S hS, wfO_internal_fmtsort h S hS, wfO_io h S hS, wfO_reflect h S hS, wfO_sync h S hS, wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_unicode {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.unicode (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.unicode ∉ ownedPkgs) (hS _ hm))).trans
    h.e_unicode) True.intro

theorem wfO_strings {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.strings (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.strings ∉ ownedPkgs) (hS _ hm))).trans
    h.e_strings) ⟨wfO_internal_gomodel h S hS, wfO_internal_bytealg h S hS, wfO_unicode_utf8 h S hS, wfO_internal_stringslite h S hS, wfO_unicode h S hS, wfO_io h S hS, wfO_sync h S hS, True.intro⟩

theorem wfO_github_com_mit_pdos_etcd_grove_examples_lib_scw {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_mit_pdos_etcd_grove_examples_lib_scw) True.intro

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

theorem wfO_encoding_hex {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.encoding.hex (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.encoding.hex ∉ ownedPkgs) (hS _ hm))).trans
    h.e_encoding_hex) ⟨wfO_errors h S hS, True.intro⟩

theorem wfO_time {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.time (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.time ∉ ownedPkgs) (hS _ hm))).trans
    h.e_time) ⟨wfO_errors h S hS, wfO_internal_gomodel h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_sort {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.sort (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.sort ∉ ownedPkgs) (hS _ hm))).trans
    h.e_sort) ⟨wfO_internal_reflectlite h S hS, wfO_math_bits h S hS, wfO_slices h S hS, True.intro⟩

theorem wfO_github_com_emirpasic_gods_utils {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.utils (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.emirpasic.gods.utils ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_emirpasic_gods_utils) ⟨wfO_time h S hS, wfO_sort h S hS, wfO_fmt h S hS, wfO_strconv h S hS, True.intro⟩

theorem wfO_github_com_emirpasic_gods_containers {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.containers (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.emirpasic.gods.containers ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_emirpasic_gods_containers) ⟨wfO_github_com_emirpasic_gods_utils h S hS, True.intro⟩

theorem wfO_github_com_emirpasic_gods_trees {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.trees (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.emirpasic.gods.trees ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_emirpasic_gods_trees) ⟨wfO_github_com_emirpasic_gods_containers h S hS, True.intro⟩

theorem wfO_encoding_json {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.encoding.json (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.encoding.json ∉ ownedPkgs) (hS _ hm))).trans
    h.e_encoding_json) ⟨wfO_reflect h S hS, wfO_sync h S hS, wfO_io h S hS, True.intro⟩

theorem wfO_github_com_emirpasic_gods_trees_redblacktree {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.trees.redblacktree (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.emirpasic.gods.trees.redblacktree ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_emirpasic_gods_trees_redblacktree) ⟨wfO_github_com_emirpasic_gods_containers h S hS, wfO_fmt h S hS, wfO_github_com_emirpasic_gods_trees h S hS, wfO_github_com_emirpasic_gods_utils h S hS, wfO_encoding_json h S hS, True.intro⟩

theorem wfO_github_com_emirpasic_gods_maps {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.maps (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.emirpasic.gods.maps ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_emirpasic_gods_maps) ⟨wfO_github_com_emirpasic_gods_containers h S hS, True.intro⟩

theorem wfO_github_com_emirpasic_gods_maps_treemap {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.emirpasic.gods.maps.treemap (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.emirpasic.gods.maps.treemap ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_emirpasic_gods_maps_treemap) ⟨wfO_github_com_emirpasic_gods_containers h S hS, wfO_github_com_emirpasic_gods_trees_redblacktree h S hS, wfO_fmt h S hS, wfO_github_com_emirpasic_gods_maps h S hS, wfO_github_com_emirpasic_gods_utils h S hS, wfO_strings h S hS, True.intro⟩

theorem wfO_github_com_imdea_software_swiftpaxos_state {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.state (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.imdea_software.swiftpaxos.state ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_imdea_software_swiftpaxos_state) ⟨wfO_encoding_binary h S hS, wfO_encoding_hex h S hS, wfO_fmt h S hS, wfO_io h S hS, wfO_strconv h S hS, wfO_sync h S hS, wfO_github_com_emirpasic_gods_maps_treemap h S hS, True.intro⟩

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

theorem wfO_context {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.context (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.context ∉ ownedPkgs) (hS _ hm))).trans
    h.e_context) ⟨wfO_errors h S hS, wfO_internal_reflectlite h S hS, wfO_sync h S hS, wfO_sync_atomic h S hS, wfO_time h S hS, True.intro⟩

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

theorem wfO_github_com_imdea_software_swiftpaxos_replica_defs {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.replica.defs (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.imdea_software.swiftpaxos.replica.defs ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_imdea_software_swiftpaxos_replica_defs) ⟨wfO_bufio h S hS, wfO_io h S hS, wfO_sync h S hS, wfO_github_com_imdea_software_swiftpaxos_state h S hS, wfO_net h S hS, wfO_os h S hS, wfO_strings h S hS, wfO_time h S hS, True.intro⟩

theorem wfO_log {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.log (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.log ∉ ownedPkgs) (hS _ hm))).trans
    h.e_log) ⟨wfO_io h S hS, wfO_sync h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_crypto_tls {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.tls (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.tls ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_tls) True.intro

theorem wfO_net_http_internal_ascii {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.net.http.internal.ascii (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.net.http.internal.ascii ∉ ownedPkgs) (hS _ hm))).trans
    h.e_net_http_internal_ascii) True.intro

theorem wfO_internal_godebug {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.godebug (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.godebug ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_godebug) ⟨wfO_internal_gomodel h S hS, wfO_syscall h S hS, True.intro⟩

theorem wfO_net_url {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.net.url (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.net.url ∉ ownedPkgs) (hS _ hm))).trans
    h.e_net_url) ⟨wfO_errors h S hS, wfO_fmt h S hS, wfO_internal_godebug h S hS, wfO_net_netip h S hS, wfO_strconv h S hS, wfO_strings h S hS, True.intro⟩

theorem wfO_vendor_golang_org_x_net_http_httpguts {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.vendor.golang_org.x.net.http.httpguts (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.vendor.golang_org.x.net.http.httpguts ∉ ownedPkgs) (hS _ hm))).trans
    h.e_vendor_golang_org_x_net_http_httpguts) True.intro

theorem wfO_net_textproto {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.net.textproto (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.net.textproto ∉ ownedPkgs) (hS _ hm))).trans
    h.e_net_textproto) ⟨wfO_sync h S hS, True.intro⟩

theorem wfO_mime_multipart {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.mime.multipart (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.mime.multipart ∉ ownedPkgs) (hS _ hm))).trans
    h.e_mime_multipart) ⟨wfO_net_textproto h S hS, True.intro⟩

theorem wfO_net_http_internal {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.net.http.internal (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.net.http.internal ∉ ownedPkgs) (hS _ hm))).trans
    h.e_net_http_internal) ⟨wfO_bufio h S hS, wfO_errors h S hS, wfO_fmt h S hS, wfO_io h S hS, True.intro⟩

theorem wfO_path {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.path (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.path ∉ ownedPkgs) (hS _ hm))).trans
    h.e_path) ⟨wfO_errors h S hS, wfO_internal_bytealg h S hS, True.intro⟩

theorem wfO_maps {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.maps (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.maps ∉ ownedPkgs) (hS _ hm))).trans
    h.e_maps) ⟨wfO_iter h S hS, True.intro⟩

theorem wfO_internal_runtime_sys {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.runtime.sys (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.runtime.sys ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_runtime_sys) True.intro

theorem wfO_internal_runtime_atomic {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.internal.runtime.atomic (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.internal.runtime.atomic ∉ ownedPkgs) (hS _ hm))).trans
    h.e_internal_runtime_atomic) True.intro

theorem wfO_runtime {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.runtime (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.runtime ∉ ownedPkgs) (hS _ hm))).trans
    h.e_runtime) ⟨wfO_internal_runtime_sys h S hS, wfO_internal_runtime_atomic h S hS, wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_go_token {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.go.token (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.go.token ∉ ownedPkgs) (hS _ hm))).trans
    h.e_go_token) ⟨wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_github_com_imdea_software_swiftpaxos_config {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.config (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.imdea_software.swiftpaxos.config ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_imdea_software_swiftpaxos_config) ⟨wfO_bufio h S hS, wfO_fmt h S hS, wfO_os h S hS, wfO_strconv h S hS, wfO_strings h S hS, wfO_time h S hS, True.intro⟩

theorem wfO_github_com_imdea_software_swiftpaxos_dlog {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.dlog (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.imdea_software.swiftpaxos.dlog ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_imdea_software_swiftpaxos_dlog) ⟨wfO_log h S hS, wfO_os h S hS, True.intro⟩

theorem wfO_github_com_imdea_software_swiftpaxos_rpc {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.rpc (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.imdea_software.swiftpaxos.rpc ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_imdea_software_swiftpaxos_rpc) ⟨wfO_io h S hS, True.intro⟩

theorem wfO_math_rand {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.math.rand (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.math.rand ∉ ownedPkgs) (hS _ hm))).trans
    h.e_math_rand) ⟨wfO_sync h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_crypto_internal_boring_sig {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.boring.sig (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.boring.sig ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_boring_sig) True.intro

theorem wfO_hash {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.hash (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.hash ∉ ownedPkgs) (hS _ hm))).trans
    h.e_hash) ⟨wfO_io h S hS, True.intro⟩

theorem wfO_crypto_internal_boring {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.boring (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.boring ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_boring) ⟨wfO_crypto_internal_boring_sig h S hS, wfO_hash h S hS, True.intro⟩

theorem wfO_crypto_internal_fips140deps_godebug {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.fips140deps.godebug (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.fips140deps.godebug ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_fips140deps_godebug) True.intro

theorem wfO_crypto_internal_fips140 {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.fips140 (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.fips140 ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_fips140) ⟨wfO_crypto_internal_fips140deps_godebug h S hS, wfO_strings h S hS, True.intro⟩

theorem wfO_crypto_internal_sysrand {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.sysrand (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.sysrand ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_sysrand) ⟨wfO_internal_gomodel h S hS, True.intro⟩

theorem wfO_crypto_internal_fips140_drbg {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.fips140.drbg (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.fips140.drbg ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_fips140_drbg) ⟨wfO_bytes h S hS, wfO_crypto_internal_fips140 h S hS, wfO_errors h S hS, wfO_crypto_internal_sysrand h S hS, wfO_io h S hS, wfO_sync h S hS, wfO_sync_atomic h S hS, True.intro⟩

theorem wfO_crypto_internal_rand {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.rand (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.rand ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_rand) ⟨wfO_crypto_internal_boring h S hS, wfO_crypto_internal_fips140_drbg h S hS, wfO_io h S hS, True.intro⟩

theorem wfO_math_big {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.math.big (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.math.big ∉ ownedPkgs) (hS _ hm))).trans
    h.e_math_big) ⟨wfO_math_bits h S hS, wfO_fmt h S hS, wfO_math h S hS, wfO_strings h S hS, wfO_errors h S hS, wfO_internal_byteorder h S hS, wfO_bytes h S hS, wfO_math_rand h S hS, wfO_slices h S hS, wfO_sync h S hS, True.intro⟩

theorem wfO_crypto_rand {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.rand (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.rand ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_rand) ⟨wfO_crypto_internal_boring h S hS, wfO_crypto_internal_fips140_drbg h S hS, wfO_crypto_internal_rand h S hS, wfO_io h S hS, wfO_math_big h S hS, True.intro⟩

theorem wfO_github_com_google_uuid {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.google.uuid (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.google.uuid ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_google_uuid) ⟨wfO_encoding_binary h S hS, wfO_sync h S hS, wfO_time h S hS, wfO_io h S hS, wfO_crypto_rand h S hS, True.intro⟩

theorem wfO_github_com_goose_lang_primitive {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.goose_lang.primitive (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.goose_lang.primitive ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_goose_lang_primitive) True.intro

theorem wfO_github_com_imdea_software_swiftpaxos_replica {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.replica (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.imdea_software.swiftpaxos.replica ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_imdea_software_swiftpaxos_replica) ⟨wfO_bufio h S hS, wfO_errors h S hS, wfO_os h S hS, wfO_sort h S hS, wfO_strings h S hS, wfO_encoding_binary h S hS, wfO_encoding_json h S hS, wfO_io h S hS, wfO_math h S hS, wfO_net h S hS, wfO_sync h S hS, wfO_time h S hS, wfO_github_com_imdea_software_swiftpaxos_config h S hS, wfO_github_com_imdea_software_swiftpaxos_dlog h S hS, wfO_github_com_imdea_software_swiftpaxos_replica_defs h S hS, wfO_github_com_imdea_software_swiftpaxos_rpc h S hS, wfO_github_com_imdea_software_swiftpaxos_state h S hS, True.intro⟩

theorem wfO_encoding_gob {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.encoding.gob (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.encoding.gob ∉ ownedPkgs) (hS _ hm))).trans
    h.e_encoding_gob) True.intro

theorem wfO_crypto_internal_fips140deps_byteorder {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.fips140deps.byteorder (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.fips140deps.byteorder ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_fips140deps_byteorder) ⟨wfO_internal_byteorder h S hS, True.intro⟩

theorem wfO_crypto_internal_fips140_sha256 {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.internal.fips140.sha256 (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.internal.fips140.sha256 ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_internal_fips140_sha256) ⟨wfO_bytes h S hS, wfO_crypto_internal_fips140 h S hS, wfO_errors h S hS, wfO_crypto_internal_fips140deps_byteorder h S hS, wfO_hash h S hS, wfO_math_bits h S hS, True.intro⟩

theorem wfO_crypto_sha256 {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.crypto.sha256 (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.crypto.sha256 ∉ ownedPkgs) (hS _ hm))).trans
    h.e_crypto_sha256) ⟨wfO_crypto_internal_boring h S hS, wfO_crypto_internal_fips140_sha256 h S hS, wfO_hash h S hS, True.intro⟩

theorem wfO_os_signal {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.os.signal (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.os.signal ∉ ownedPkgs) (hS _ hm))).trans
    h.e_os_signal) ⟨wfO_os h S hS, wfO_sync h S hS, True.intro⟩

theorem wfO_github_com_imdea_software_swiftpaxos_hook {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.imdea_software.swiftpaxos.hook (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.imdea_software.swiftpaxos.hook ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_imdea_software_swiftpaxos_hook) ⟨wfO_os h S hS, wfO_os_signal h S hS, wfO_syscall h S hS, True.intro⟩

theorem wfO_github_com_anishathalye_porcupine {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.github_com.anishathalye.porcupine (gOff S G) :=
  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.github_com.anishathalye.porcupine ∉ ownedPkgs) (hS _ hm))).trans
    h.e_github_com_anishathalye_porcupine) ⟨wfO_context h S hS, wfO_sort h S hS, wfO_time h S hS, wfO_fmt h S hS, wfO_strings h S hS, True.intro⟩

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

/-- net/http's facts at a table in which it is initialized (its imports avoid the owned packages). -/
theorem wfX_net_http {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) (hn : pkg_id.net.http ∉ S) : GetIsPkgInitProp pkg_id.net.http (gOff S G) :=
  And.intro ((gOff_ne S G _ hn).trans h.e_net_http) ⟨wfO_context h S hS, wfO_crypto_tls h S hS, wfO_errors h S hS, wfO_fmt h S hS, wfO_io h S hS, wfO_log h S hS, wfO_net_http_internal_ascii h S hS, wfO_net_url h S hS, wfO_slices h S hS, wfO_strings h S hS, wfO_sync h S hS, wfO_sync_atomic h S hS, wfO_time h S hS, wfO_vendor_golang_org_x_net_http_httpguts h S hS, wfO_net h S hS, wfO_mime_multipart h S hS, wfO_net_textproto h S hS, wfO_strconv h S hS, wfO_math h S hS, wfO_net_http_internal h S hS, wfO_path h S hS, wfO_sort h S hS, wfO_bufio h S hS, wfO_maps h S hS, wfO_runtime h S hS, True.intro⟩

/-- net/rpc's facts at a table in which it and the owned libraries it imports are initialized (its other imports avoid the owned packages). -/
theorem wfX_net_rpc {G : GoString → IProp GF} (h : BootG G) (S : List GoString)
    (hS : ∀ q ∈ S, q ∈ ownedPkgs) (hn : pkg_id.net.rpc ∉ S) (hn_net_http : pkg_id.net.http ∉ S) :
    GetIsPkgInitProp pkg_id.net.rpc (gOff S G) :=
  And.intro ((gOff_ne S G _ hn).trans h.e_net_rpc) ⟨wfO_bufio h S hS, wfO_errors h S hS, wfO_io h S hS, wfO_log h S hS, wfO_net h S hS, wfX_net_http h S hS hn_net_http, wfO_sync h S hS, wfO_go_token h S hS, True.intro⟩

end table

end github_com.imdea_software.swiftpaxos.examples.swiftnet
end Perennial
