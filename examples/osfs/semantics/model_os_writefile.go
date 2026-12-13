//go:build linux

package semantics

import (
	"os"
)

// os.WriteFile is Go's body; an empty File.Write is a zero-byte write(2), a
// step of the Linux file extension (WriteEmpty) with any errno, which NoIoErr
// makes 0 on a writable fd of a covered file (translation, and trusted-model
// changes: a draft pending review, 2026-11-13; the extension step and its
// NoIoErr clause 2026-12-11, etcd-grove#92, pending review).
//
// Decision: WriteFile is translated (OpenFile with O_WRONLY|O_CREATE|O_TRUNC,
// Write, Close: the models). A Write of an empty slice, which Go issues as a
// zero-byte write(2) (poll.FD.Write: one write(2) of p[0:0], EINTR retried),
// is the extension's WriteEmpty: (0, nil) or (0, &PathError{"write", name,
// Errno(e)}) for any errno, on any fd, nothing changing, the offset unchanged
// (until 2026-11-13 a panic: the answer depends on the fd's mode, which the
// model does not know; from 2026-11-13 to 2026-12-11 the same outcomes, the
// errno a gomodel.ChooseUint64 that no assumption on steps reaches, so no
// premise made WriteFile, fileutil.IsDirWriteable and wal.Create error-free).
// The extension allows every outcome; the environment assumption NoIoErr
// (assumption_no_io_err.go) covers WriteEmpty on a writable fd of a covered
// file (IoCovers) and there allows errno 0 only. EINTR is not retried by the
// model (it may return it; Go does not): more outcomes than Go.
//
// Lean: models/os/model.go: File.Write (the empty case), translated
// (Code/os.lean); models/os/stubs.go: fsWriteEmpty, its model
// TrustedCode/os.lean: fsWriteEmpty.impl; GooseLang/Ext/Fs/Impl.lean:
// WriteEmpty; GooseLang/Ext/Fs/Assumptions.lean: IoCovers (WriteEmpty), NoIoErr;
// Code/os.lean: WriteFile.impl (translated). Specs: GooseLang/Ext/Fs/
// WriteEmpty.lean (wp_osWriteEmpty, wp_osWriteEmptyW), Proof/os/OffLong.lean
// (os.File.Write.wp_emptyK, wp_emptyNE).
//
// Allowed: below, the file .touch made (empty) and WriteFile nil; without
// NoIoErr, any errno from the open, the empty write or the close; under
// NoIoErr with .touch covered, the empty write's (0, nil) only (the writable
// fd: WriteFile opens O_WRONLY).
// Excluded: .touch with data; the empty write changing anything; under
// NoIoErr, an error from an empty write on a writable fd of a covered file.
// Not excluded on a read-only fd, even under NoIoErr: (0, nil) as well as
// EBADF (Linux gives EBADF; the extension claims less).
//
// Why: documented (POSIX write(): "If nbyte is zero and the file is a regular
// file, the write() function may detect and return errors as described below.
// In the absence of errors, or if error detection is not performed, the
// write() function shall return zero and have no other results"; the errors
// write(2) lists for a regular file are EBADF for an fd not open for writing
// and the environment's: EIO, ENOSPC, EDQUOT, EINTR, EPERM (a sealed file,
// not one of the roots'), which NoIoErr assumes away) and measured (TestEmptyWrite: (0, nil) on a writable
// fd, EBADF on a read-only one, the size and the offset unchanged; passed on
// the stock-ext4 configuration on 2026-12-13, Linux 7.0.0-1014-aws:
// notes/axiom-review/fs-config/out/osmodel-v5-stock-ext4-run-2026-12-13-image2-full.txt).
// etcd's fileutil.IsDirWriteable writes an empty file with WriteFile (from
// TouchDirAll, the WAL's directory check: wal.Create's CreateDirAll).
func WriteEmptyFile(dir string) {
	os.WriteFile(dir+"/.touch", []byte(""), 0o600)
	os.Remove(dir + "/.touch")
}
