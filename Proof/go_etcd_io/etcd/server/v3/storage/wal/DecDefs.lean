/- Lean-first (no Rocq counterpart).
# The WAL decoder's vocabulary (W3a of `notes/wal-fsext-plan.md`)

The specs of `decoder.go` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/`) are stated over a
decoder that reads a list of files, each through a `fileutil.FileBufReader` over a
`fileutil.FileReader` read as a stream (`io.readerStream`): the file system enters only through
each file's contract (`decFile`), which the client proves of its `*os.File` readers. The decoder's
ghost state is the pure model's (`WalEncDecoder.lean`, `goDecode`): the files left (their bytes),
`lastValidOff` and the CRC.

* `decRdErr bs eof IoE r e`: the errors a file's reader may return after delivering `r`: `io.EOF`
  at the end of the bytes `bs` only, or an I/O error of the client's set `IoE` (which the decoder
  passes on as it is). `decRdE` adds the evidence the reader gives with each error: `errors.Is(e,
  io.EOF)`'s answer (`isEofAns`; 2026-11-14, ledger "the readers' errors and `errors.Is`": the answer
  on an I/O error is a heap fact, a `*PathError`'s `Err` field, which no pure `IoE` can carry), and on
  an I/O error `errors.Is(e, io.ErrUnexpectedEOF)`'s, `false` (`ioUeof`, `notUeof`; ledger 2026-11-14,
  "`decoder.Decode.spec`: no `io.ErrUnexpectedEOF` answer"), which `Decode` passes on with the error.
* `fileInfoOk fi n`: the `fs.FileInfo` `fi`'s `Size()` returns `n` and its `Name()` some string.
* `decFile IoE eof F` (persistent): `F.fr` (a `fileutil.FileReader`) reads `F.bs` as the stream
  `F.S` (each state a prefix of the bytes, the errors `decRdE`'s), its `FileInfo()` (from any state,
  which it keeps) returns an `IoE` error with its `errors.Is(_, io.EOF)` answer (`decAns`) or a file
  info of size `|F.bs|`; `|F.bs| + 2^12 < 2^62` (a `bufio` refill reads 4 KiB past the position, at most
  past the end: `io.readerStream`'s bound on each read).
* `ownFbr fbr IoE eof F r`: the `*FileBufReader` at `fbr` over `F`, having delivered `r`.
* `ownDecoder d IoE eof fs off c live`: the `*decoder` at `d` over the files `fs` left (its
  `brs`), `lastValidOff = off`, its CRC digest at `c` (over the WAL's Castagnoli table), the mutex
  `d.mu` (guarding nothing: the decoder is owned). When `live`, the first file's reader has
  delivered exactly its first `off` bytes and the others nothing (what `Decode` needs to step as
  `goDecode`); after an error that consumed bytes (a short read, a bad frame) it is not.
* `isEofOk IoE eof ueof` (persistent): `errors.Is(e, io.EOF)` answers `e == io.EOF` on `nil`,
  `io.EOF` and `io.ErrUnexpectedEOF` (the I/O errors' answers come with them, `decRdE`), `io.EOF`
  is neither `io.ErrUnexpectedEOF` nor an `IoE` error, and `io.ErrUnexpectedEOF` is no `IoE` error
  (since 2026-11-14, `wal-vsnap2`: an `IoE` error carries `notUeof`): from `errors.Is`'s spec and the two
  `errors.New` allocations (`wal_decEnv`, `openAtIndex.lean`). (Without `¬ IoE io.EOF` a reader
  could end a file early with `io.EOF`, and the decoder would go on in the next file.)
-/
module

public import Spec.errors.ErrReadable
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.bufio.Defs
public import Perennial.Proof.sync.Base
public import Spec.fmt.ErrorfErrsNot
public import Spec.fmt.ErrorfWraps
public import Perennial.Proof.encoding.binary.Base
public import Spec.go_etcd_io.etcd.pkg.v3.crc.digest__Write
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncDecoder
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Codec
public import Proof.go_etcd_io.raft.v3.Base
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode
open WalEnc

section pure
variable [GooseExts]

/-- See the file header. -/
def decRdErr (bs : List w8) (eof : GoInterface) (IoE : GoInterface → Prop) (r : List w8)
    (e : GoInterface) : Prop :=
  (r = bs ∧ e = eof) ∨ IoE e

end pure

/-- A file the decoder reads: its `fileutil.FileReader` (an interface value), its bytes, and the
stream state of its reader (`io.readerStream`'s `S`). -/
structure DecFile [GooseExts] (GF : BundledGFunctors) where
  fr : GoInterfaceOk
  bs : List w8
  S : List w8 → IProp GF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
def fileInfoOk (fi : GoInterface) (n : Nat) : IProp GF :=
  iprop(∃ fii : GoInterfaceOk, ⌜fi = GoInterface.ok fii⌝ ∗
    (□ {{ (True : IProp GF) }} (App (Val #(methods fii.ty go!"Size" fii.v)) (Val #()))
        {{ RET #(W64 n); True }}) ∗
    (□ {{ (True : IProp GF) }} (App (Val #(methods fii.ty go!"Name" fii.v)) (Val #()))
        {{ (s : GoString), RET #s; True }}))

instance fileInfoOk_persistent (fi : GoInterface) (n : Nat) :
    Persistent (fileInfoOk (GF := GF) fi n) := by
  unfold fileInfoOk; infer_instance

/-- **`errors.Is(e, io.EOF)` answers whether `e` is `io.EOF`** (persistent). -/
def isEofAns (e eof : GoInterface) : IProp GF :=
  iprop(□ {{ (True : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #e)) (Val #eof))
    {{ (b : Bool), RET #b; ⌜b = decide (e = eof)⌝ }})

instance isEofAns_persistent (e eof : GoInterface) : Persistent (isEofAns (GF := GF) e eof) := by
  unfold isEofAns; infer_instance

/-- **`errors.Is(e, io.ErrUnexpectedEOF)` answers `false`** (persistent), for the value `io.ErrUnexpectedEOF`
holds: what a reader's I/O error (a `*PathError` of an errno) gives, so that a caller accepting
`io.ErrUnexpectedEOF` as the end (`validSnapshotEntries`, `Verify`, `ReadAll` in read mode) does not take an
I/O error for it (ledger 2026-11-14, "`decoder.Decode.spec`: no `io.ErrUnexpectedEOF` answer"); and
`errors.Is(e, _)` returns on every pointer target (`errIsTerm`, since 2026-11-14, `wal-vsnap4`: `ValidSnapshotEntries`'
retry test on the decoder's I/O errors; ledger, "no `errors.Is` termination on their errors"). -/
def notUeof (e : GoInterface) : IProp GF :=
  iprop((□ ∀ ueof : GoInterface, globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ueof -∗
    {{ (True : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #e)) (Val #ueof))
    {{ (b : Bool), RET #b; ⌜b = false⌝ }}) ∗ errIsTerm e)

instance notUeof_persistent (e : GoInterface) : Persistent (notUeof (GF := GF) e) := by
  unfold notUeof; infer_instance

/-- **An error of `IoE` is not `io.ErrUnexpectedEOF` for `errors.Is`** (persistent): `e` is `nil` or no
I/O error, or `notUeof e`, and a program can read `e` (`errReadable`, p2-su-err, 2026-12-24). -/
def ioUeof (IoE : GoInterface → Prop) (e : GoInterface) : IProp GF :=
  iprop(⌜e = GoInterface.nil ∨ ¬ IoE e⌝ ∨ notUeof e ∗ errReadable e)

instance ioUeof_persistent (IoE : GoInterface → Prop) (e : GoInterface) :
    Persistent (ioUeof (GF := GF) IoE e) := by
  unfold ioUeof; infer_instance

/-- **The answer of `errors.Is(err, io.EOF)` on an error that may be `nil`** (persistent): `err` is
`nil` or the call answers whether `err` is `io.EOF`. -/
def decAns (eof err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ isEofAns err eof)

instance decAns_persistent (eof err : GoInterface) : Persistent (decAns (GF := GF) eof err) := by
  unfold decAns; infer_instance

/-- See the file header: a reader's error, with `errors.Is(_, io.EOF)`'s answer on it. -/
def decRdE (bs : List w8) (eof : GoInterface) (IoE : GoInterface → Prop) (r : List w8)
    (e : GoInterface) : IProp GF :=
  iprop(⌜decRdErr bs eof IoE r e⌝ ∗ isEofAns e eof ∗ ioUeof IoE e)

instance decRdE_persistent (bs : List w8) (eof : GoInterface) (IoE : GoInterface → Prop)
    (r : List w8) (e : GoInterface) : Persistent (decRdE (GF := GF) bs eof IoE r e) := by
  unfold decRdE; infer_instance

/-- See the file header. -/
def decFile (IoE : GoInterface → Prop) (eof : GoInterface) (F : DecFile GF) : IProp GF :=
  iprop(io.readerStream F.fr F.S (decRdE F.bs eof IoE) ∗
    (□ ∀ r, F.S r -∗ ⌜r <+: F.bs⌝) ∗
    (□ ∀ r, {{ F.S r }} (App (Val #(methods F.fr.ty go!"FileInfo" F.fr.v)) (Val #()))
        {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err);
            F.S r ∗ ⌜err ≠ GoInterface.nil → IoE err⌝ ∗ decAns eof err ∗ ioUeof IoE err ∗
            (⌜err = GoInterface.nil⌝ -∗ fileInfoOk fi F.bs.length) }}) ∗
    ⌜F.fr.ty ≠ go.GoType.PointerType _root_.Perennial.bufio.Reader.ty ∧ F.bs.length + 2 ^ 12 < 2 ^ 62⌝)

instance decFile_persistent (IoE : GoInterface → Prop) (eof : GoInterface) (F : DecFile GF) :
    Persistent (decFile IoE eof F) := by
  unfold decFile; infer_instance

variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

/-- See the file header. -/
def ownFbr (fbr : Loc) (IoE : GoInterface → Prop) (eof : GoInterface) (F : DecFile GF)
    (r : List w8) : IProp GF :=
  iprop(∃ (b : Loc) (fi err : GoInterface),
    fbr ↦□ go_etcd_io.etcd.client.pkg.v3.fileutil.FileBufReader.mk b fi err ∗
    decFile IoE eof F ∗
    bufio.ownReader b F.fr F.S (decRdE F.bs eof IoE) r ∗
    ⌜err ≠ GoInterface.nil → IoE err⌝ ∗ decAns eof err ∗ ioUeof IoE err ∗
    (⌜err = GoInterface.nil⌝ -∗ fileInfoOk fi F.bs.length))

/-- The CRC digest the decoder holds (`d.crc`, `crc.New(prev, crcTable)`), at `c`, with `hash/crc32`
initialized (crc32-hooks2, 2026-11-22: its `Update` reads the package's state, etcd-grove#14). -/
def ownDecCrc (h : GoInterface) (c : w32) : IProp GF :=
  iprop(∃ (l tab : Loc),
    ⌜h = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.crc.digest.ty) #l⌝ ∗
    l ↦ go_etcd_io.etcd.pkg.v3.crc.digest.mk c tab ∗ tab ↦□ hash.crc32.castagnoliTableArr ∗
    isPkgInit (PROP := IProp GF) pkg_id.hash.crc32)

/-- The files' readers: each at its delivered bytes (`rs`). -/
def ownFbrs (IoE : GoInterface → Prop) (eof : GoInterface) :
    List Loc → List (DecFile GF) → List (List w8) → IProp GF
  | [], [], [] => iprop(True)
  | fbr :: fbrs, F :: fs, r :: rs => iprop(ownFbr fbr IoE eof F r ∗ ownFbrs IoE eof fbrs fs rs)
  | _, _, _ => iprop(False)

theorem ownFbrs_snoc (IoE : GoInterface → Prop) (eof : GoInterface) (x : Loc) (F : DecFile GF)
    (r : List w8) :
    ∀ (fbrs : List Loc) (fs : List (DecFile GF)) (rs : List (List w8)),
    fbrs.length = fs.length → fs.length = rs.length →
    ownFbrs IoE eof fbrs fs rs ∗ ownFbr x IoE eof F r ⊢
      ownFbrs IoE eof (fbrs ++ [x]) (fs ++ [F]) (rs ++ [r])
  | [], [], [], _, _ => by
    simp only [ownFbrs, List.nil_append]
    iintro ⟨-, H⟩
    iframe
  | b :: bs, G :: gs, q :: qs, h1, h2 => by
    simp only [List.cons_append, ownFbrs]
    iintro ⟨⟨Hb, Hbs⟩, H⟩
    iframe
    iapply ownFbrs_snoc IoE eof x F r bs gs qs (by simpa using h1) (by simpa using h2)
    iframe
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | _, [], _ :: _, _, h2 => by simp at h2
  | _, _ :: _, [], _, h2 => by simp at h2

/-- What the files' readers have delivered when the decoder is live at `off`. -/
def liveRs : List (DecFile GF) → Nat → List (List w8)
  | [], _ => []
  | F :: fs, off => F.bs.take off :: fs.map (fun _ => [])

/-- See the file header. -/
def ownDecoder (d : Loc) (IoE : GoInterface → Prop) (eof : GoInterface) (fs : List (DecFile GF))
    (off : Nat) (c : w32) (live : Bool) : IProp GF :=
  iprop(∃ (sl : GoSlice) (fbrs : List Loc) (h : GoInterface) (rs : List (List w8)),
    (∃ γm, sync.isMutex γm (structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"mu" d) (BI.pure True : IProp GF)) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"brs" d ↦ sl ∗
    sl ↦*□ fbrs ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"lastValidOff" d ↦ W64 off ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"crc" d ↦ h ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.decoder go!"continueOnCrcError" d ↦ false ∗
    ownDecCrc h c ∗
    ownFbrs IoE eof fbrs fs rs ∗
    ⌜off < 2 ^ 62 ∧ (live → rs = liveRs fs off)⌝)

/-- The WAL's CRC table (`crcTable = crc32.MakeTable(crc32.Castagnoli)`, decoder.go's package
variable, wal.go:69): the Castagnoli table, read-only, of an initialized `hash/crc32` (crc32-hooks2,
2026-11-22: what `crc32.Update` needs since its `update` reads the package's state, etcd-grove#14). -/
def walCrcTable : IProp GF :=
  iprop(∃ tab : Loc,
    globalAddr go_etcd_io.etcd.server.v3.storage.wal.crcTable ↦□ tab ∗
    tab ↦□ hash.crc32.castagnoliTableArr ∗ isPkgInit (PROP := IProp GF) pkg_id.hash.crc32)

instance walCrcTable_persistent : Persistent (walCrcTable (GF := GF)) := by
  unfold walCrcTable; infer_instance

/-- See the file header. -/
def isEofOk (IoE : GoInterface → Prop) (eof ueof : GoInterface) : IProp GF :=
  iprop(⌜eof ≠ ueof ∧ ¬ IoE eof ∧ ¬ IoE ueof⌝ ∗
    □ ∀ e : GoInterface, ⌜e = GoInterface.nil ∨ e = eof ∨ e = ueof⌝ →
    {{ (True : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #e)) (Val #eof))
    {{ (b : Bool), RET #b; ⌜b = decide (e = eof)⌝ }})

instance isEofOk_persistent (IoE : GoInterface → Prop) (eof ueof : GoInterface) :
    Persistent (isEofOk (GF := GF) IoE eof ueof) := by
  unfold isEofOk; infer_instance

end defs

/-! ## The errors `Decode` returns -/

section pure
variable [GooseExts]

/-- **The error `Decode` returns for a stop** (`decodeRecord`, decoder.go:88-158): `io.EOF` at the
end; `io.ErrUnexpectedEOF` itself for a short length word or frame and a torn bad record; some
non-nil error other than `io.EOF` otherwise (a `fmt.Errorf` wrapping `io.ErrUnexpectedEOF` or
`ErrCRCMismatch`, `proto.Unmarshal`'s error): a reader looping to `io.EOF` (`ReadAll`) does not take a
bad frame for the end (ledger 2026-11-14, "the error's identity"). -/
def stopErr (eof ueof : GoInterface) : WalStop → GoInterface → Prop
  | .eof, e => e = eof
  | .shortLen, e | .shortData, e | .badRec true, e => e = ueof
  | _, e => e ≠ GoInterface.nil ∧ e ≠ eof

end pure

/-! ## What `Decode` needs and gives -/

section post
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

/-- **The decoder's environment** (persistent): the packages it calls initialized, `io.EOF` and
`io.ErrUnexpectedEOF` at `eof`/`ueof`, `errors.Is(_, io.EOF)` on the readers' errors
(`isEofOk`), the WAL's CRC table, `walpb.ErrCRCMismatch` (read by `Record.Validate`) and
protobuf's `proto` initialized (`proto.Unmarshal`). `errors.Is(ErrCRCMismatch, io.EOF)` is false
(`errTreeNot`; two `errors.New` allocations, a client obligation as `isEofOk`), and so is
`errors.Is(ErrCRCMismatch, io.ErrUnexpectedEOF)` (since 2026-12-10, F12 (D1): a non-torn CRC mismatch is a hard stop), and `errors.Is` on it
returns for every pointer target (`errTreeTerm`: a leaf; 2026-11-14, `wal-vsnap3`). As error trees since
2026-11-22, which `Record.Validate`'s `fmt.Errorf` needs (ledger 2026-11-22, "`fmt.ErrorfErrsNot.spec`/
`fmt.ErrorfErrsTerm.spec` -- premises no proof can use"). A program can read `ErrCRCMismatch` (`errReadable`, 2026-12-24). -/
def decEnv (IoE : GoInterface → Prop) (eof ueof : GoInterface) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
    isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPkgInit (PROP := IProp GF) pkg_id.sync ∗
    isPkgInit (PROP := IProp GF) pkg_id.bufio ∗
    globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
    globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ueof ∗
    isEofOk IoE eof ueof ∗ walCrcTable ∗
    (∃ e : GoInterfaceOk,
      globalAddr go_etcd_io.etcd.server.v3.storage.wal.walpb.ErrCRCMismatch ↦□ GoInterface.ok e ∗
      errOk e ∗ errTreeNot (GoInterface.ok e) eof ∗ errTreeNot (GoInterface.ok e) ueof ∗
      errTreeTerm (GoInterface.ok e) ∗ errReadable (GoInterface.ok e)) ∗
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto)

instance decEnv_persistent (IoE : GoInterface → Prop) (eof ueof : GoInterface) :
    Persistent (decEnv (GF := GF) IoE eof ueof) := by
  unfold decEnv; infer_instance


/-- **`errors.Is(err, io.ErrUnexpectedEOF)` by the stop `s`** (persistent; F12 (D1), 2026-12-10, ledger "the WAL reader's
soft-stop hole"): at a stop whose error Go's `errors.Is` takes for `io.ErrUnexpectedEOF` (`s.unexpectedEOF`: a short
length word or frame and a torn bad record return `ueof` itself, a frame too large and a torn CRC mismatch
`fmt.Errorf("%w...", io.ErrUnexpectedEOF)`) the call answers `true` (`errIsYes`); at any other stop but the end (a
`proto` failure, a CRC mismatch, `fmt.Errorf("%w...", ErrCRCMismatch)`) the error is in a tree with no `ueof` and no
`Is` answering `true` (`errTreeNot`), so it answers `false`. -/
def decUeS (ueof : GoInterface) (s : WalStop) (err : GoInterface) : IProp GF :=
  if s.unexpectedEOF then errIsYes err ueof
  else if s = .eof then iprop(True) else errTreeNot err ueof

instance decUeS_persistent (ueof : GoInterface) (s : WalStop) (err : GoInterface) :
    Persistent (decUeS (GF := GF) ueof s err) := by
  unfold decUeS; split
  · infer_instance
  · split <;> infer_instance

/-- **What `Decode` (and `decodeRecord`) returns from the live decoder `(fs, off, c)`**: what
`goDecode` says (a record in `*rp` and the decoder live at the next frame; or the stop's error,
the decoder live only at the end), with the files left a suffix of `fs` and the streams of the files
before it given back (`fs.take k`); or an I/O error of `IoE`
(a failed `FileInfo` of the file reached, or a failed read), the decoder no longer live, its files
again a suffix of `fs` and the streams before it given back (since 2026-11-14, `wal-vsnap2`; ledger,
"the I/O arm loses the files' streams"); or
`proto.Unmarshal` failed on a frame (`GoFail`: bytes that are no record's encoding), the decoder
no longer live and the record not given back. At a stop, `errors.Is(err, io.ErrUnexpectedEOF)`'s answer by its kind
(`decUeS`; F12 (D1), 2026-12-10). (The body of `decPost`.) -/
def decPostB (C : WalCodec) (d rp : Loc) (IoE : GoInterface → Prop) (eof ueof : GoInterface)
    (fs : List (DecFile GF)) (off : Nat) (c : w32) (err : GoInterface) : IProp GF :=
  iprop((∃ k : Nat, ([∗list] F ∈ fs.take k, ∃ q, F.S q) ∗ match goDecode C (fs.map (·.bs)) off c with
      | .ok r fs' off' c' =>
        ⌜err = GoInterface.nil ∧ (fs.drop k).map (·.bs) = fs'⌝ ∗ ownRec rp r ∗
          ownDecoder d IoE eof (fs.drop k) off' c' true
      | .stop s fs' off' c' =>
        ⌜stopErr eof ueof s err ∧ (fs.drop k).map (·.bs) = fs'⌝ ∗ decUeS ueof s err ∗ ownRecAny rp ∗
          ownDecoder d IoE eof (fs.drop k) off' c' (decide (s = .eof))) ∨
    (⌜IoE err⌝ ∗ notUeof err ∗ ownRecAny rp ∗
      ∃ (k : Nat) (off' : Nat) (c' : w32), ([∗list] F ∈ fs.take k, ∃ q, F.S q) ∗
        ownDecoder d IoE eof (fs.drop k) off' c' false) ∨
    (∃ (k : Nat) (s : WalStop) (off' : Nat) (c' : w32),
      ⌜GoFail C (fs.map (·.bs)) off c s ((fs.drop k).map (·.bs)) off' c' ∧ stopErr eof ueof s err⌝ ∗
      decUeS ueof s err ∗ ([∗list] F ∈ fs.take k, ∃ q, F.S q) ∗ ownDecoder d IoE eof (fs.drop k) off' c' false))

/-- **`errors.Is(err, io.ErrUnexpectedEOF)` returns** (persistent): `err` is `nil`, or `errors.Is(err, _)`
returns on every pointer target (`errIsTerm`: `Decode`'s own errors), or answers `false` on
`io.ErrUnexpectedEOF` (`notUeof`: a reader's I/O error). No answer on `Decode`'s own errors: Go's on
`fmt.Errorf("%w ...", io.ErrUnexpectedEOF)` (`true`) is not Perennial's `fmt` model's (ledger 2026-11-14, "no
`errors.Is(_, io.ErrUnexpectedEOF)` termination"). And a program can read `err` (`errReadable`, p2-su-err, 2026-12-24). -/
def decUe (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∨ errIsTerm err ∨ notUeof err) ∗ errReadableOrNil err)

instance decUe_persistent (err : GoInterface) : Persistent (decUe (GF := GF) err) := by
  unfold decUe; infer_instance

/-- **What `Decode` (and `decodeRecord`) returns** (`decPostB`), with `errors.Is(err, io.EOF)`'s answer
on it (`decAns`) and `errors.Is(err, io.ErrUnexpectedEOF)`'s termination (`decUe`; since 2026-11-14,
`wal-vsnap3`). `io.EOF` itself is returned only at `goDecode`'s `.eof` stop (`stopErr`, and `IoE`
excludes it: `isEofOk`). -/
def decPost (C : WalCodec) (d rp : Loc) (IoE : GoInterface → Prop) (eof ueof : GoInterface)
    (fs : List (DecFile GF)) (off : Nat) (c : w32) (err : GoInterface) : IProp GF :=
  iprop(decPostB C d rp IoE eof ueof fs off c err ∗ decAns eof err ∗ decUe err)

end post

end WalFs
end EtcdGrove
end Perennial
