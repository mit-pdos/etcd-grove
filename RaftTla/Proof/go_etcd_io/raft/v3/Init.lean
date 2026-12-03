/-
Lean-first (no Rocq counterpart).

# Package initialization of `go.etcd.io/raft/v3` and its subpackages (2026-10-12)

The `wp_initialize'` of raft, `quorum`, `tracker` and `confchange`, from their initializers:
each initializes its imports and runs its package-level variable initializers, and gives
the package's `isPkgInit` (`Base.lean`). For raft that is `isInitialized`: the error
variables (non-`nil`, and for the three the proofs compare against, of a pointer type, from
`errors.New`), `globalRand` with its mutex, `emptyState`, the message tables.

Two things are not facts of the model, and are premises:
* `raftpb`'s and `proto`'s untranslated initializers and `init`s are trusted no-op models
  (2026-10-20: `TrustedCode/go_etcd_io/raft/v3/raftpb.lean`,
  `TrustedCode/google_golang_org/protobuf/proto.lean`), and raftpb's descriptor tables
  `file_raft_proto_goTypes` and `_depIdxs` are translated. `raftpb`'s and `proto`'s call the
  generated `protoreflect`/`protoimpl` theorems, so they (and `quorum`'s, `tracker`'s,
  `confchange`'s) are stated at `HasLC.hasLC`, with their package's `Assumptions`.
  (Raft v3.7, stage R4: `proto` is new, raft imports it; `reflect` is gone, `ConfState.Equivalent`
  no longer calling `reflect.DeepEqual`; `emptyState` is a pointer, `&pb.HardState{}`.)
* `log.New` (raft's `defaultLogger`, `discardLogger`) is translated and proved by Perennial
  (`log.wp_New`, since Perennial `03c7e1f4c`); until 2026-12-02 the class `log.NewModel`
  (`Proof/log/NewModel.lean`, deleted) assumed that the name `log.New` stood for a model.

`os`'s `wp_initialize'` was here until 2026-11-03; it is now generated (`Proof/os/Init.lean`,
`etc/gen-init.py`), since every project translates against this repository's `os` (project
bboltfs's). Since 2026-11-07 it has no trust-boundary axiom: `os`'s initializers are translated,
but for the trusted models of `Stdin`, `Stdout`, `Stderr` and `runtime_args`
(`TrustedCode/os.lean`); until then `os.opaqueInitsOk`, `os.Stderr_init`, `os.initFuncsOk`.
-/
module

public import Perennial.Proof.strconv.Link
public import Perennial.Proof.time.Link
public import RaftTla.Proof.go_etcd_io.raft.v3.Base
public import Perennial.Proof.context
public import Perennial.Proof.context.NewErrorString
public import Perennial.Proof.log
public import RaftTla.Proof.os.Init
public import RaftTla.Proof.google_golang_org.protobuf.reflect.protoreflect.Init
public import RaftTla.Proof.google_golang_org.protobuf.runtime.protoimpl.Init
public import RaftTla.Proof.google_golang_org.protobuf.encoding.protowire.Init
public import Proof.models_lab.pbcodec.Init
public import Proof.models_lab.jsoncodec.Init
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode


/-- `x ∈ [a, ..., x, ...]`, linear in the list. -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

section init_lc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem google_golang_org.protobuf.proto.wp_initialize' [HasExt reflectExt]
    [google_golang_org.protobuf.proto.Assumptions] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.google_golang_org.protobuf.proto get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val google_golang_org.protobuf.proto.initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  -- (#37 stage S3b, 2026-12-02: `proto` from its model, the entry points with bodies) `emptyBuf`,
  -- the `[0]byte` the model's `Marshal` slices
  wp_apply wp_GlobalAlloc (V := GoArray w8 0) google_golang_org.protobuf.proto.emptyBuf _ as HemptyBuf
  -- (#37 S3c-generic) `proto`'s fact: its address is not `nil`
  ihave %HemptyBuf := typedPointsto_not_null _ _ _ $$ HemptyBuf
  -- (2026-10-22) `internal/pragma`, which `MarshalOptions` (translated since) names
  wp_apply google_golang_org.protobuf.internal.pragma.wp_initialize' _ Hinit.2.2.2.1 $$ Hown
    as ⟨Hown, #H0⟩
  -- (#37 stage S3b) `encoding/protowire`, whose `DefaultRecursionLimit` the model's `Unmarshal` reads
  wp_apply google_golang_org.protobuf.encoding.protowire.wp_initialize' _ Hinit.2.2.1 $$ Hown
    as ⟨Hown, #H2⟩
  wp_apply google_golang_org.protobuf.reflect.protoreflect.wp_initialize' _ Hinit.2.1 $$ Hown
    as ⟨Hown, #H1⟩
  -- errUnknown, errDecode, errRecursionDepth, wireTypes, errRequiredNotSet: their trusted
  -- initializers do nothing
  wp_call
  wp_call
  wp_call
  wp_call
  wp_call
  -- init.0: its trusted model does nothing
  wp_func_call
  wp_call
  iframe Hown
  is_pkg_init_finish

theorem go_etcd_io.raft.v3.raftpb.wp_initialize' [HasExt reflectExt]
    [go_etcd_io.raft.v3.raftpb.Assumptions] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.raft.v3.raftpb get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val go_etcd_io.raft.v3.raftpb.initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoSlice) go_etcd_io.raft.v3.raftpb.file_raft_proto_depIdxs _ as HdepIdxs
  wp_apply wp_GlobalAlloc (V := GoSlice) go_etcd_io.raft.v3.raftpb.file_raft_proto_goTypes _ as HgoTypes
  wp_apply wp_GlobalAlloc (V := Loc) go_etcd_io.raft.v3.raftpb.ConfChangeType_value _ as HConfChangeType_value
  wp_apply wp_GlobalAlloc (V := Loc) go_etcd_io.raft.v3.raftpb.ConfChangeType_name _ as HConfChangeType_name
  wp_apply wp_GlobalAlloc (V := Loc) go_etcd_io.raft.v3.raftpb.ConfChangeTransition_value _ as HConfChangeTransition_value
  wp_apply wp_GlobalAlloc (V := Loc) go_etcd_io.raft.v3.raftpb.ConfChangeTransition_name _ as HConfChangeTransition_name
  wp_apply wp_GlobalAlloc (V := Loc) go_etcd_io.raft.v3.raftpb.MessageType_value _ as HMessageType_value
  wp_apply wp_GlobalAlloc (V := Loc) go_etcd_io.raft.v3.raftpb.MessageType_name _ as HMessageType_name
  wp_apply wp_GlobalAlloc (V := Loc) go_etcd_io.raft.v3.raftpb.EntryType_value _ as HEntryType_value
  wp_apply wp_GlobalAlloc (V := Loc) go_etcd_io.raft.v3.raftpb.EntryType_name _ as HEntryType_name
  repeat (first
    | wp_apply google_golang_org.protobuf.runtime.protoimpl.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H10⟩
    | wp_apply google_golang_org.protobuf.reflect.protoreflect.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H9⟩
    -- (#37 stage S3b) `sync/atomic` and `models.lab/pbcodec`, which the `PbModel*` methods call
    | wp_apply sync.atomic.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H8⟩
    | wp_apply models_lab.pbcodec.wp_initialize' _ Hinit.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H7⟩
    -- (ax-codec item 3) `models.lab/jsoncodec`, which `ConfState`'s `JSONModel*` methods call
    | wp_apply models_lab.jsoncodec.wp_initialize' _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H6⟩
    | wp_apply slices.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H5⟩
    | wp_apply google_golang_org.protobuf.proto.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #H4⟩
    | wp_apply strings.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #H3⟩
    | wp_apply strconv.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #H2⟩
    | wp_apply fmt.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #H1⟩
    | wp_auto)
  wp_apply (wp_map_make1 (K := w32) (V := GoString) _ _) as %m0 Hm0
  repeat (first
    | wp_apply (wp_mapInsert (K := w32) (V := GoString) _ m0 _ _ _) $$ Hm0 as Hm0
    | wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := w32) _ _) as %m1 Hm1
  repeat (first
    | wp_apply (wp_mapInsert (K := GoString) (V := w32) _ m1 _ _ _) $$ Hm1 as Hm1
    | wp_auto)
  wp_apply (wp_map_make1 (K := w32) (V := GoString) _ _) as %m2 Hm2
  repeat (first
    | wp_apply (wp_mapInsert (K := w32) (V := GoString) _ m2 _ _ _) $$ Hm2 as Hm2
    | wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := w32) _ _) as %m3 Hm3
  repeat (first
    | wp_apply (wp_mapInsert (K := GoString) (V := w32) _ m3 _ _ _) $$ Hm3 as Hm3
    | wp_auto)
  wp_apply (wp_map_make1 (K := w32) (V := GoString) _ _) as %m4 Hm4
  repeat (first
    | wp_apply (wp_mapInsert (K := w32) (V := GoString) _ m4 _ _ _) $$ Hm4 as Hm4
    | wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := w32) _ _) as %m5 Hm5
  repeat (first
    | wp_apply (wp_mapInsert (K := GoString) (V := w32) _ m5 _ _ _) $$ Hm5 as Hm5
    | wp_auto)
  wp_apply (wp_map_make1 (K := w32) (V := GoString) _ _) as %m6 Hm6
  repeat (first
    | wp_apply (wp_mapInsert (K := w32) (V := GoString) _ m6 _ _ _) $$ Hm6 as Hm6
    | wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := w32) _ _) as %m7 Hm7
  repeat (first
    | wp_apply (wp_mapInsert (K := GoString) (V := w32) _ m7 _ _ _) $$ Hm7 as Hm7
    | wp_auto)
  -- file_raft_proto_enumTypes, _msgTypes: their trusted initializers do nothing
  wp_call
  wp_call
  -- file_raft_proto_goTypes, _depIdxs: translated slice literals, stored
  wp_apply wp_slice_literal (V := GoInterface) (t := go.any)
  try (isplitr; (ipureintro; rfl))
  iintro %goTypes ⟨-, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  wp_auto
  wp_apply wp_slice_literal (V := w32) (t := go.int32)
  try (isplitr; (ipureintro; rfl))
  iintro %depIdxs ⟨-, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  wp_auto
  -- (Q9, 2026-11-09) the package fact: `MessageType_name`'s table, read-only; (#25, 2026-11-23)
  -- `ConfChangeTransition_name`'s and `ConfChangeType_name`'s too
  ipersist HMessageType_name
  imod ownMap_persist _ _ _ $$ Hm2 with Hm2
  ipersist Hm2
  ipersist HConfChangeTransition_name
  imod ownMap_persist _ _ _ $$ Hm4 with Hm4
  ipersist Hm4
  ipersist HConfChangeType_name
  imod ownMap_persist _ _ _ $$ Hm6 with Hm6
  ipersist Hm6
  -- init.0: its trusted model does nothing
  wp_func_call
  wp_call
  iframe Hown
  is_pkg_init_finish
  iunfold go_etcd_io.raft.v3.raftpb.nameTableOk
  unfold go_etcd_io.raft.v3.raftpb.msgTypeNames go_etcd_io.raft.v3.raftpb.ccTypeNames
    go_etcd_io.raft.v3.raftpb.ccTransitionNames
  isplitr
  · iexists m2; iframe #
  isplitr
  · iexists m6; iframe #
  · iexists m4; iframe #

end init_lc


section init2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem go_etcd_io.raft.v3.quorum.wp_initialize' [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.raft.v3.quorum get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val go_etcd_io.raft.v3.quorum.initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.quorum }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoArray w8 4) go_etcd_io.raft.v3.quorum._VoteResult_index _ as _
  wp_apply strconv.wp_initialize' _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H6⟩
  wp_apply strings.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H5⟩
  wp_apply slices.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #H4⟩
  wp_apply math.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #H3⟩
  wp_apply fmt.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #H2⟩
  wp_apply cmp.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #H1⟩
  iframe Hown
  is_pkg_init_finish

theorem go_etcd_io.raft.v3.tracker.wp_initialize' [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.raft.v3.tracker get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val go_etcd_io.raft.v3.tracker.initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.tracker }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoArray GoString 3) go_etcd_io.raft.v3.tracker.prstmap _ as _
  wp_apply go_etcd_io.raft.v3.raftpb.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H5⟩
  wp_apply go_etcd_io.raft.v3.quorum.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #H4⟩
  wp_apply strings.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #H3⟩
  wp_apply slices.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #H2⟩
  wp_apply fmt.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #H1⟩
  iframe Hown
  is_pkg_init_finish

theorem go_etcd_io.raft.v3.confchange.wp_initialize' [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.raft.v3.confchange get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val go_etcd_io.raft.v3.confchange.initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply go_etcd_io.raft.v3.tracker.wp_initialize' _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H6⟩
  wp_apply go_etcd_io.raft.v3.raftpb.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #H5⟩
  wp_apply go_etcd_io.raft.v3.quorum.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #H4⟩
  wp_apply strings.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #H3⟩
  wp_apply fmt.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #H2⟩
  wp_apply errors.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #H1⟩
  iframe Hown
  is_pkg_init_finish

end init2

namespace go_etcd_io.raft.v3

section raft_init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- What `errors.wp_New_ptr` says of its error is what `IsNewError` asks. -/
theorem isNewError_of_ptr {ii : GoInterfaceOk} (h : errors.IsPointerError ii) :
    IsNewError (interface.ok ii) := by
  obtain ⟨T, l, h1, h2⟩ := h
  obtain ⟨ty, v⟩ := ii
  simp only at h1 h2
  subst h1 h2
  exact ⟨T, l, rfl⟩

theorem os_isPkgInit_Stderr :
    isPkgInit (PROP := IProp GF) pkg_id.os ⊢
      ∃ f : Loc, typedPointsto (globalAddr os.Stderr) f DFrac.discard := by
  with_unfolding_all exact (isPkgInit_access (PROP := IProp GF) pkg_id.os).trans sep_elim_left

theorem io_isPkgInit_Discard :
    isPkgInit (PROP := IProp GF) pkg_id.io ⊢
      ∃ w : GoInterface, typedPointsto (globalAddr io.Discard) w DFrac.discard := by
  with_unfolding_all exact (isPkgInit_access (PROP := IProp GF) pkg_id.io).trans sep_elim_left

theorem wp_initialize' [HasExt reflectExt]
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.go_etcd_io.raft.v3 get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoArray Bool 23) isResponseMsg _ as HisResp
  wp_apply wp_GlobalAlloc (V := GoArray Bool 23) isLocalMsg _ as HisLocal
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrSnapshotTemporarilyUnavailable go.error as HESU
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrUnavailable go.error as HEU
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrSnapOutOfDate go.error as HESOOD
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrCompacted go.error as HEC
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrStepPeerNotFound go.error as HESP
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrStepLocalMsg go.error as HESL
  wp_apply wp_GlobalAlloc (V := GoInterface) errBreak go.error as HEB
  wp_apply wp_GlobalAlloc (V := GoArray GoString 4) stmap _ as HSM
  wp_apply wp_GlobalAlloc (V := Loc) globalRand _ as HGR
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrProposalDropped go.error as HEPD
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrStopped go.error as HES
  wp_apply wp_GlobalAlloc (V := Loc) emptyState _ as HEmpty
  wp_apply wp_GlobalAlloc (V := GoInterface) raftLogger Logger.ty as HraftLogger
  wp_apply wp_GlobalAlloc (V := sync.Mutex) raftLoggerMu _ as HraftLoggerMu
  wp_apply wp_GlobalAlloc (V := Loc) discardLogger _ as _
  wp_apply wp_GlobalAlloc (V := Loc) defaultLogger _ as _
  -- (2026-11-08) `state_trace.go`'s imports (raft translated under the `goose` tag)
  wp_apply _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd20⟩
  wp_apply _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd19⟩
  wp_apply encoding.binary.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd18⟩
  wp_apply go_etcd_io.raft.v3.tracker.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd17⟩
  wp_apply go_etcd_io.raft.v3.quorum.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd16⟩
  wp_apply go_etcd_io.raft.v3.confchange.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd15⟩
  wp_apply strings.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd14⟩
  wp_apply slices.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd13⟩
  wp_apply math.big.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd12⟩
  wp_apply math.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd11⟩
  wp_apply crypto.rand.wp_initialize' hfips _ Hinit.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd10⟩
  wp_apply bytes.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd9⟩
  wp_apply context.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd8⟩
  wp_apply sync.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply os.wp_initialize' _ Hinit.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply log.wp_initialize' _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply io.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply fmt.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply go_etcd_io.raft.v3.raftpb.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply google_golang_org.protobuf.proto.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hdp⟩
  wp_apply errors.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hd1⟩
  icases os_isPkgInit_Stderr $$ Hd6 with ⟨%stderr, #Hstderr⟩
  icases io_isPkgInit_Discard $$ Hd4 with ⟨%discard, #Hdiscard⟩
  iapply wp_fupd
  repeat (first
    | (wp_apply log.wp_New $$ Hd5 as %_ ⟨%_, _⟩)
    | (wp_apply _root_.Perennial.errors.wp_New_errorString as %_ ⟨#_, #_⟩)
    | wp_auto)
  iStructNamed «$r0»
  imod sync.init_Mutex iprop(True) ⊤ («$r0_ptr».[lockedRand, go!"mu"]) $$ mu [] with #Hmu
  · inext
    itrivial
  -- (premise-fixes-4) `raftLoggerMu`, owning `raftLogger` (stored by the initializer above)
  imod sync.init_Mutex (iprop(∃ l : GoInterface, (globalAddr raftLogger ↦ l : IProp GF))) ⊤
      (globalAddr raftLoggerMu) $$ HraftLoggerMu [HraftLogger] with #HloggerMu
  · inext
    iexists _
    iframe HraftLogger
  -- (stage R4 phase 3) `emptyState`'s struct: its cells (all `nil`) frozen, its hidden fields
  -- as `pbMsg` (`hsRO es ⟨0, 0, 0⟩` unfolded, `Base.lean`): `state` and `sizeCache` into the
  -- `protobuf` invariant, the unknown fields frozen
  ihave %HesNN := typedPointsto_not_null $$ «$r0»
  icases typedPointsto_split _ _ _ $$ «$r0» with Hes
  simp only [TypedPointsto.typedPointstoDef]
  icases Hes with ⟨Hst, HeT, HeV, HeC, Heuf, Hesc, -⟩
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod inv_alloc (nroot.@"protobuf") ⊤
      iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32),
        _.[raftpb.HardState, go!"state"] ↦ st ∗ _.[raftpb.HardState, go!"sizeCache"] ↦ sc)
      $$ [Hst Hesc] with #HesPb
  · inext
    iexists _, _
    iframe Hst Hesc
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Heuf with #Heuf
  imod ownSlice_persist _ _ _ $$ Hnil with #Hnil
  ipersist HES
  ipersist HEPD
  ipersist HGR
  ipersist HEmpty
  ipersist HeT
  ipersist HeV
  ipersist HeC
  ipersist HEC
  ipersist HEU
  ipersist HESU
  ipersist HESP
  ipersist HESL
  ipersist HEB
  ipersist HESOOD
  ipersist HisLocal
  ipersist HisResp
  ipersist HSM
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  imodintro
  unfold isInitialized isLockedRand
  iexists _, _, _, _, _, _, _, _, _, _
  ihave #HEB' : iprop(∃ eb : GoInterface, (globalAddr errBreak ↦□ eb : IProp GF) ∗
      ⌜eb ≠ interface.nil ∧ IsNewError eb⌝) $$ [HEB]
  · iexists _
    iframe HEB
    ipureintro
    exact ⟨nofun, ⟨_, _, rfl⟩⟩
  -- (raft v3.7, stage R4) `emptyState = &pb.HardState{}`: a pointer to a fresh zero struct,
  -- as `hsRO es ⟨0, 0, 0⟩` unfolded (phase 3)
  ihave #HEmpty' : iprop(∃ es : Loc, (globalAddr emptyState ↦□ es : IProp GF) ∗ ⌜es ≠ null⌝ ∗
      (es.[raftpb.HardState, go!"Term"] ↦□ null : IProp GF) ∗
      (es.[raftpb.HardState, go!"Vote"] ↦□ null : IProp GF) ∗
      (es.[raftpb.HardState, go!"Commit"] ↦□ null : IProp GF) ∗
      inv (nroot.@"protobuf") iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState)
          (sc : w32),
        es.[raftpb.HardState, go!"state"] ↦ st ∗ es.[raftpb.HardState, go!"sizeCache"] ↦ sc) ∗
      (∃ us : GoSlice, (es.[raftpb.HardState, go!"unknownFields"] ↦□ us : IProp GF) ∗
        us ↦*□ ([] : List w8)))
      $$ [HEmpty HeT HeV HeC HesPb Heuf Hnil]
  · iexists _
    iframe HEmpty HeT HeV HeC HesPb
    isplitr
    · ipureintro; exact HesNN
    iexists _
    iframe Heuf Hnil
  ihave #HESOOD' : iprop(∃ e : GoInterface, (globalAddr ErrSnapOutOfDate ↦□ e : IProp GF))
      $$ [HESOOD]
  · iexists _; iexact HESOOD
  -- (Q8 stage 1, slice 2) `stmap`'s literal, the role names
  ihave #HSM' : (globalAddr stmap ↦□ stmapV : IProp GF) $$ [HSM]
  · unfold stmapV
    iexact HSM
  iframe HES HEPD HGR HEmpty' HEC HEU HESU HESP HESL HisLocal HisResp Hmu HEB' HESOOD' HSM' HloggerMu
  simp only [named, EtcdGrove.errorsNewVar]
  iframe #
  ipureintro
  exact ⟨nofun, nofun, ⟨_, _, rfl⟩, nofun, nofun,
    ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, nofun, by unfold localMsgsV; rfl⟩

end raft_init

end go_etcd_io.raft.v3

end Perennial
