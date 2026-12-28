/- Download a snapshot into an initially absent part file. -/
module

public import Proof.go_etcd_io.etcd.client.v3.snapshot.hasChecksum
public import Proof.go_etcd_io.etcd.client.v3.SnapshotReadyLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotPartLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotRenameLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotSyncLinked
public import Proof.go_etcd_io.etcd.client.v3.New
public import Proof.github_com.dustin.go_humanize.Bytes
public import Proof.fmt.ErrorfWrap
public import Proof.go_uber_org.zap.Logger__Named
public import Proof.go_etcd_io.etcd.client.v3.SnapshotPartCloseLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotCleanupLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb Fs
open go_etcd_io.etcd.api.v3 etcd_dist
open _root_.Perennial.go_etcd_io.etcd.client.v3 (Config)
open go_etcd_io.etcd.client.v3.snapshot (SaveWithVersion)
open client

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.snapshot.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj]
variable [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30)]

/-- A successful download leaves the exact received bytes at the new
name. The length test by itself cannot tell whether the stream ended
early. The final response count is sufficient to recover the image. -/
def savedAt (b : GoString) (j : Ino) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (vs : GoString)
    (γ : StreamNames) (xs : List SnapshotRespC) (finish : Completion GF := none) : IProp GF :=
  iprop(∃ (src dst : NamesH) (i : Ino) (m : OsMeta)
      (eof : GoInterface) (c : SnapshotRespC),
    osNames j (.only [b ++ go!".part"]) (.own 1) src ∗ osNames j (.only [b]) (.own 1) dst ∗
    osMeta i (.own 1) m.synced ∗ osBytes i 0 (.own 1) ((payload xs).map durB) ∗
    eofIs eof ∗ recvEndWith finish γ noRefine xs eof ∗
    ⌜src.cur !! (b ++ go!".part") = none ∧ dst.cur !! b = some (.file i) ∧
      m.synced.size = (payload xs).length ∧ io.cpOk m ∧ Saved accept digest xs ∧
      vs = c.version ∧ Progress accept digest [] c ∧
      xs ≠ [] ∧ (payload xs).length % 512 = 32 ∧
      (FinalCount xs → ∃ D T, accept D T ∧ RestoreInput D T digest (payload xs))⌝)

omit [go_etcd_io.etcd.client.v3.snapshot.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [HasExt reflectExt] [HasExt clockExt] [go.BasicIntoValInj] [ThreadBoundLe GF (2 ^ 30)] in
/-- A successful publication has seen a first response. Eliminate the
replay-before-first exception using that fact and the actual EOF value. -/
theorem savedAt.finish (b : GoString) (j : Ino) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (vs : GoString) (γ : StreamNames) (xs : List SnapshotRespC)
    (f : StreamNames → List SnapshotRespC → IProp GF) :
    savedAt b j accept digest vs γ xs (some f) ⊢ savedAt b j accept digest vs γ xs ∗ □ f γ xs := by
  unfold savedAt
  iintro ⟨%src, %dst, %i, %m, %eof, %c, Hsrc, Hdst, Hm, Hb, #Heof, #Hend, %hs⟩
  have hn : xs ≠ [] := hs.2.2.2.2.2.2.2.1
  iunfold recvEndWith at Hend
  icases Hend with ⟨#Hbase, #Hdone⟩
  isplitl
  · iexists src, dst, i, m, eof, c
    iframe Hsrc Hdst Hm Hb Heof
    iunfold recvEndWith
    iframe Hbase %hs
  · imodintro
    iapply Hdone $$ Heof
    ipureintro; exact hn

private theorem length_check (n : w64) (l : Nat) (hn : sint.Z n = l)
    (h : BitVec.srem n (W64 512) = W64 32) : sint.Z n % 512 = 32 := by
  have hx : n.msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; word
  rw [BitVec.srem, hx, show (W64 512).msb = false by decide] at h
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.umod_eq, BitVec.toNat_umod] at h'
  change n.toNat % 512 = 32 at h'
  have hl : n.toNat = l := by word
  omega

/-- The EOF proof follows the response list through the writer goroutine,
the pipe receipt, io.Copy, sync and rename. The stream opener chooses the
completion it can justify, including no completion for ordinary streams. -/
theorem SaveWithVersion.wp_withCompletion (lg : Loc) (cfg : Config) (ep : GoString)
    (d b : GoString) (R : Roots) (j : Ino) (qd qc : Qp) (hs ht : NamesH)
    (hb : NameOk b) (hpart : hs.cur !! (b ++ go!".part") = none) (hdb : ht.cur !! b = none)
    (ci : GoInterfaceOk) (V : WEnv GF)
    (hu : cfg.Username' = []) (hp : ∀ b ∈ ep, passthroughByteOk b)
    (hclean : FsNoErr) (hpath : PathFits (child d b))
    (hfits : PathFits (child d (b ++ go!".part")))
    (cd : context.ContextDesc (IProp GF)) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (servers : IProp GF) (finish : Completion GF)
    (hsnap : ∀ cl mp : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
          clientF cl go!"Maintenance" ↦□
            (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp : GoInterface) ∗
          isMaintenanceClient cl ep ∗ servers ∗
          ctxOk ci cd ∗ ctxErrClient ci cd }}
        (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
          go!"SnapshotWithVersion")) (Val #(GoInterface.ok ci)))
      {{ (out : Loc) (err : GoInterface), RET (PairV #out #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ versionedPipe out ci accept digest noRefine finish) ∨
        (⌜out = null ∧ err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err)) }}) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.snapshot ∗
      levelTok 0 ∗ clientCfgOk cfg [ep] ∗ zapLoggerOk lg ∗ lg.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" ∗
      servers ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ context.isContext ci cd ∗
      osInv ∗ osSharedInv R ∗ osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      osNames j (.only [b ++ go!".part"]) (.own 1) hs ∗ osNames j (.only [b]) (.own 1) ht }}
    (App (App (App (App (Val (@! SaveWithVersion)) (Val #(GoInterface.ok ci))) (Val #lg))
      (Val #cfg)) (Val #(child d b)))
  {{ (vs : GoString) (err : GoInterface), RET (PairV #vs #err); levelTok 0 ∗
       (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ osPathS R d (.own qd) j ∗
         osCallPerm (callKey R d) qc ∗
         ∃ (γ : StreamNames) (xs : List SnapshotRespC), savedAt b j accept digest vs γ xs finish)) }} := by
  wp_start as ⟨Hl, #Hcfg, #Hlg, #Hz0, Hservers, #Hctx, #Hce, #Hci, #Hi, #Hs, Hd, Hc, Hsrc, Hdst⟩
  ihave #Hz : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hcl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (zap.Logger.Named.wp_proofEmpty lg go!"client" (by decide)) $$ [$Hz $Hlg $Hz0] as %named ⟨#Hnamed, -⟩
  iunfold clientCfgOk at Hcfg
  icases Hcfg with ⟨#Heps, #Hopts, %Hcfg, -, #Htracing⟩
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  rw [decide_eq_true (show cfg.Endpoints'.len = W64 1 by have := Hel.1; simp at this; word)]
  wp_auto
  let cfg' := { cfg with Logger' := named }
  ihave #Hconf : clientCfgOk (GF := GF) cfg' [ep] $$ []
  · unfold clientCfgOk cfg'
    iframe Heps Hopts Hnamed Htracing
    ipureintro
    exact Hcfg
  ihave #Hauth : clientAuthPre (GF := GF) cfg' [ep] (fun _ => iprop(True)) $$ []
  · iapply clientAuthPre_anon cfg' [ep] _ hu
  wp_apply (clientv3.New.wp_proofMaint client.v3.wp_newClient cfg' [ep] V (fun _ => iprop(True)))
    $$ [$Hcl $Hpb $Hl $Hconf $Hauth] as %cl %err ⟨Hl, Hnew⟩
  icases Hnew with (⟨%he, #Hnew, -, -, #Hm⟩ | %he)
  rotate_left
  · cases err with
    | nil => exact absurd rfl he.1
    | ok e =>
      wp_auto
      iapply HΦ
      iframe Hl
      ileft
      ipureintro; exact he.1
  subst err
  ihave #Hclose := isNewClient_close cl [ep] V $$ Hnew
  ihave #Hready := clientMaintenance_singleton cl ep cfg' hu hp $$ Hm
  ihave ⟨%mp, #Hmp⟩ := isMaintenanceClient_field cl ep $$ Hready
  wp_auto
  ihave #Hos : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  rw [part_path d b]
  wp_apply wp_open_part d (b ++ go!".part") R j qd qc hs (part_name_ok b hb) hpart
    $$ [$Hos $Hi $Hs $Hd $Hc $Hsrc] as %f %ferr ⟨Hd, Hc, Hopened⟩
  icases Hopened with (⟨%fd, %i, %hs', %hopen, Hsrc, Hf, Hfd, Hoff, Htr⟩ | ⟨%hbad, -⟩)
  rotate_left
  · exact (hbad.2.2 ⟨hclean.on, hfits⟩).elim
  obtain ⟨rfl, hfd, hsrc⟩ := hopen
  try wp_auto
  wp_apply client.zap.wp_String as %field -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [field]
  isplitr
  · ipureintro; rfl
  iintro %fields ⟨Hfields, -⟩
  wp_auto
  wp_apply client.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
  try wp_auto
  imod machineClockLb_min with #Hmclk
  wp_apply (_root_.Perennial.time.wp_Now _) $$ [$Hmclk] as %start -
  try wp_auto
  wp_apply (hsnap cl mp)
    $$ [$Hcl $Hl $Hmp $Hready $Hservers $Hctx $Hce] as %resp %serr ⟨Hl, Hresp⟩
  icases Hresp with (⟨%he, Hpipe⟩ | ⟨%hfail, #Hstat⟩)
  subst serr
  ihave ⟨%rc, %first, %ph, %c, Hsnap, Hhdr, Hver, -, -, %hp0, #Hrc, Hpipe⟩ :=
    versionedPipe.forCopy resp ci accept digest noRefine finish $$ Hpipe
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z cfg.Endpoints'.len by have := Hel.1; simp at this; word)]
  wp_apply wp_load_slice_index (t := go.string) cfg.Endpoints' (sint.Z (W64 0)) [ep] DFrac.discard ep (by decide) $$ [Heps] as -
  · iframe Heps; ipureintro; rfl
  try wp_auto
  wp_apply client.zap.wp_String as %field2 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [field2]
  isplitr
  · ipureintro; rfl
  iintro %fields2 ⟨Hfields2, -⟩
  wp_auto
  wp_apply client.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
  try wp_auto
  wp_apply clientPipe.wp_copy f fd (child d (b ++ go!".part")) ⟨i, false, true, none, none⟩
    rc ci cd noRefine accept digest hfd rfl finish
    $$ [$Hi $Hos $Hf $Hfd $Hoff $Htr $Hcl $Hci $Hpipe] as %n %cerr ⟨Hf, Hfd, Hcopy⟩
  iunfold copyResult at Hcopy
  icases Hcopy with (⟨%γ, %xs, %eof, %hcopied, #Heof, #Hend, Hoff, Hfile, %hc⟩ | Hfail)
  obtain ⟨rfl, hn, hsaved⟩ := hcopied
  try wp_auto
  wp_apply hasChecksum.wp_proof n $$ [$Hpkg]
  try wp_auto
  wp_if_destruct
  wp_apply wp_fsync_copy f fd (child d (b ++ go!".part")) ⟨i, false, true, none, none⟩ (· = payload xs)
    $$ [$Hi $Hf $Hfd $Hfile] as %syncerr ⟨Hf, Hfd, Hsync⟩
  icases Hsync with (⟨%he, %m, %file, Hm, Hb, %hf⟩ | ⟨%hes, #Herr, Hdst'⟩)
  · subst syncerr
    obtain ⟨hok, hlen, rfl⟩ := hf
    try wp_auto
    wp_apply wp_close_part f fd (child d (b ++ go!".part")) i _
      $$ [$Hi $Hf $Hfd $Hoff] as %fce ⟨Hf, Hoff, %he, -⟩
    have hfce := he.resolve_right (fun h => h hclean)
    subst fce
    try wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z cfg.Endpoints'.len by have := Hel.1; simp at this; word)]
    wp_apply wp_load_slice_index (t := go.string) cfg.Endpoints' (sint.Z (W64 0)) [ep] DFrac.discard ep (by decide) $$ [Heps] as -
    · iframe Heps; ipureintro; rfl
    try wp_auto
    wp_apply client.zap.wp_String as %f1 -
    wp_apply go_humanize.Bytes.wp_proof as %sz -
    wp_apply client.zap.wp_String as %f2 -
    wp_apply (_root_.Perennial.time.wp_Since _) $$ [$Hmclk] as %took -
    wp_apply client.zap.wp_Duration as %f3 -
    wp_apply client.zap.wp_String as %f4 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1,f2,f3,f4]
    isplitr
    · ipureintro; rfl
    iintro %fields3 ⟨Hfields3, -⟩
    wp_auto
    wp_apply client.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
    try wp_auto
    have hfits' : PathFits (child d b ++ go!".part") := by rwa [part_path]
    have hrename := wp_rename_part (GF := GF) d b R j i qd qc hs' ht m (payload xs)
      hb hsrc hdb hlen hclean.on hfits' hpath
    rw [part_path] at hrename
    wp_apply hrename $$ [$Hi $Hs $Hd $Hc $Hsrc $Hdst $Hm $Hb]
      as ⟨Hd, Hc, Hm, Hb, %hs2, %ht2, Hsrc, Hdst, %hren⟩
    try wp_auto
    wp_apply client.zap.wp_String as %f5 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f5]
    isplitr
    · ipureintro; rfl
    iintro %fields4 ⟨Hfields4, -⟩
    wp_auto
    wp_apply client.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
    try wp_auto
    iunfold io.rcCloseOk at Hrc
    icases Hrc with ⟨%ri, %hri, #Hcr⟩
    obtain rfl := GoInterface.ok.inj hri
    wp_apply Hcr as %rce %hrce
    subst rce
    try wp_auto
    wp_apply wp_close_part_again f (child d (b ++ go!".part")) $$ [$Hos $Hf]
      as %e2 ⟨Hf, %he2, -, %target, #Htarget, #Hyes⟩
    cases e2
    case nil => exact (he2 rfl).elim
    try wp_auto
    iunfold errIsYes at Hyes
    wp_apply Hyes
    try wp_auto
    have hdir : PathFits d := by
      have hpre : d <+: child d b := ⟨[slashB] ++ b, by simp [child]⟩
      exact ⟨Nat.lt_of_le_of_lt hpre.length_le hpath.1, fun s hs hl => hpath.2 s (hs.trans hpre.isInfix) hl⟩
    have hcleanup := wp_cleanup_part_ok (GF := GF) d b R j qd qc hs2 hb hren.1 hclean hdir hfits'
    rw [part_path] at hcleanup
    wp_apply hcleanup $$ [$Hos $Hi $Hs $Hd $Hc $Hsrc] as ⟨Hd, Hc, Hsrc⟩
    try wp_auto
    wp_apply client.v3.Client.wp_Close cl $$ [$Hcl $Hclose] as %ec -
    cases ec
    all_goals
      try wp_auto
      try
        wp_apply client.zap.wp_Error as %ef -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [ef]
        isplitr
        · ipureintro; rfl
        iintro %sl ⟨Hsl, -⟩
        wp_auto
        wp_apply client.zap.Logger.wp_Error lg _ _ $$ [$Hz $Hlg]
        try wp_auto
      iapply HΦ
      iframe Hl
      iright
      iframe Hd Hc
      isplitr
      · ipureintro; rfl
      iexists γ, xs
      iunfold savedAt
      iexists hs2, ht2, i, m, eof, c
      iframe Hsrc Hdst Hm Hb Heof Hend
      ipureintro
      have hmod : (payload xs).length % 512 = 32 := by
        have := length_check n _ hn Hif
        omega
      have hxs : xs ≠ [] := by
        intro he
        simp [he, payload] at hmod
      exact ⟨hren.1, hren.2.1, hren.2.2, hok, hsaved, rfl, hp0, hxs, hmod,
        fun hz => (hc hz).mp (length_check n _ hn Hif)⟩
  -- Snapshot, Copy, the length check or Fsync failed. Save's results
  -- are unnamed, so assignments to err in the defers do not change them.
  all_goals
    first
    | cases syncerr
      case nil => exact (hes rfl).elim
      rename_i ei
      try wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok ei]
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
      · iPkgInit
      iunfold fmtErrorOkOrNil at Herr
      rw [show go!"could not fsync snapshot: %w" = go!"could not fsync snapshot: " ++ go!"%w" from rfl]
      wp_apply (fmt.ErrorfWrap.wp_proof go!"could not fsync snapshot: " _ ei (DFrac.own 1) (by decide))
        $$ [$Hfmt $Hsl $Herr] as %err' -
      try wp_auto
    | cases serr
      case nil => exact (hfail.2.1 rfl).elim
      wp_auto
    | wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.int64 #n]
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      wp_apply _root_.Perennial.fmt.wp_Errorf_argsWf _ _ _ (.cons_int _ _ _ (.int64 n) .nil)
        $$ [$Hsl] as %err' -
      try wp_auto

    | icases Hfail with ⟨%hne, #Herr, %o, Hoff, Hpart⟩
      cases cerr
      case nil => exact (hne rfl).elim
      rename_i ei
      try wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok ei]
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
      · iPkgInit
      iunfold fmtErrorOkOrNil at Herr
      rw [show go!"could not write snapshot: %w" = go!"could not write snapshot: " ++ go!"%w" from rfl]
      wp_apply (fmt.ErrorfWrap.wp_proof go!"could not write snapshot: " _ ei (DFrac.own 1) (by decide))
        $$ [$Hfmt $Hsl $Herr] as %err' -
      try wp_auto
  all_goals
    try
      iunfold io.rcCloseOk at Hrc
      icases Hrc with ⟨%ri, %hri, #Hcr⟩
      obtain rfl := GoInterface.ok.inj hri
      wp_apply Hcr as %rce %hrce
      subst rce
      try wp_auto
    wp_apply wp_close_part f fd (child d (b ++ go!".part")) i _
      $$ [$Hi $Hf $Hfd $Hoff] as %fce ⟨Hf, Hoff, %hec, -⟩
    have hfce := hec.resolve_right (fun h => h hclean)
    subst fce
    try wp_auto
    have hcleanup := wp_cleanup_part_file_ok (GF := GF) d b R j i qd qc hs' hb hsrc
      (by rw [part_path]; exact hclean.on) (by rw [part_path]; exact hfits)
    rw [part_path] at hcleanup
    wp_apply hcleanup $$ [$Hos $Hi $Hs $Hd $Hc $Hsrc] as ⟨Hd, Hc, %hrem, Hsrc, %habs⟩
    try wp_auto
    wp_apply client.v3.Client.wp_Close cl $$ [$Hcl $Hclose] as %ec -
    cases ec
  all_goals
    try wp_auto
    try
      wp_apply client.zap.wp_Error as %ef -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [ef]
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      wp_apply client.zap.Logger.wp_Error lg _ _ $$ [$Hz $Hlg]
      try wp_auto
    iapply HΦ
    iframe Hl
    ileft
    ipureintro
    intro he
    cases he

theorem SaveWithVersion.wp_proof (lg : Loc) (cfg : Config) (ep : GoString)
    (d b : GoString) (R : Roots) (j : Ino) (qd qc : Qp) (hs ht : NamesH)
    (hb : NameOk b) (hpart : hs.cur !! (b ++ go!".part") = none) (hdb : ht.cur !! b = none)
    (ci : GoInterfaceOk) (V : WEnv GF)
    (hu : cfg.Username' = []) (hp : ∀ b ∈ ep, passthroughByteOk b)
    (hclean : FsNoErr) (hpath : PathFits (child d b))
    (hfits : PathFits (child d (b ++ go!".part")))
    (cd : context.ContextDesc (IProp GF)) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hreq : streamReqModelOf GF etcdserverpb.SnapshotRequest.ty = some pbSnapshotRequestT)
    (hrep : streamRepModelOf GF etcdserverpb.SnapshotResponse.ty = some pbSnapshotResponseT)
    (finish : Completion GF := none) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.snapshot ∗
      levelTok 0 ∗ clientCfgOk cfg [ep] ∗ zapLoggerOk lg ∗ lg.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" ∗
      registered [ep] accept digest finish ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ context.isContext ci cd ∗
      osInv ∗ osSharedInv R ∗ osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      osNames j (.only [b ++ go!".part"]) (.own 1) hs ∗ osNames j (.only [b]) (.own 1) ht }}
    (App (App (App (App (Val (@! SaveWithVersion)) (Val #(GoInterface.ok ci))) (Val #lg))
      (Val #cfg)) (Val #(child d b)))
  {{ (vs : GoString) (err : GoInterface), RET (PairV #vs #err); levelTok 0 ∗
       (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ osPathS R d (.own qd) j ∗
         osCallPerm (callKey R d) qc ∗
         ∃ (γ : StreamNames) (xs : List SnapshotRespC), savedAt b j accept digest vs γ xs finish)) }} := by
  exact SaveWithVersion.wp_withCompletion lg cfg ep d b R j qd qc hs ht hb hpart hdb ci V
    hu hp hclean hpath hfits cd accept digest (registered [ep] accept digest finish) finish
    (fun cl mp => Client.SnapshotWithVersion.wp_proof cl mp ep ci cd accept digest hreq hrep finish)

end Perennial.EtcdGrove.backend.SnapshotPipe
