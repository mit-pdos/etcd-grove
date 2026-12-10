//go:build linux

package semantics

import (
	"os"
)

// os.WriteFile is Go's body; an empty File.Write is the extension's write of
// no bytes, WriteEmpty, whose errno it returns (translation, and a
// trusted-model change; a draft pending review, 2026-11-13; the extension step
// 2026-12-10, #85, option (a), pending Upamanyu's and Frans's approval).
//
// Decision: WriteFile is translated (OpenFile with O_WRONLY|O_CREATE|O_TRUNC,
// Write, Close: the models). A Write of an empty slice, which Go issues as one
// zero-byte write(2) (poll.FD.Write's loop runs once), is one extension step,
// WriteEmpty(fd): any errno, 0 included, on any fd, nothing changing (no data
// step, the offset unchanged). The model returns (0, nil) on errno 0 and (0,
// &PathError{"write", name, Errno(e)}) on another. The semantics excludes no
// errno: an errno on a writable fd (EIO of a shut-down ext4, EROFS of an
// emergency read-only one) is an error outcome, which the premise on I/O
// errors, NoIoErr, excludes on a covered file as it does every other call's
// (IoCovers: a file's fd with write access, OsFd.writable, Linux's
// FMODE_WRITE, of a covered inode; ErrnoZero: errno 0). On an fd without
// write access (a read-only file's, a directory's) the errno stays free and
// uncovered: Linux gives EBADF, but write(2) and POSIX say only that the call
// "may" detect the error, so the semantics keeps 0 and every errno there, as
// before; the step needs nothing of the fd. Until 2026-12-10 the model chose
// the errno with no step, so that no premise could exclude an error from
// fileutil.IsDirWriteable's probe (the #85 lead's finding, bdA6: wal.Create's
// CreateDirAll, wal.go:143). Until 2026-11-13 a panic. (Option (b), not taken:
// (0, nil) on a writable fd in the semantics itself, through a query of the
// fd's mode; it assumed ext4 is never shut down or emergency read-only, which
// configuration C does not state.)
//
// Lean: models/os/model.go: (*File).Write (the l == 0 case; translated,
// Code/os.lean: File.Write.impl), fsWriteEmpty (models/os/stubs.go: write(fd,
// buf, 0); its GooseLang model TrustedCode/os.lean: fsWriteEmpty.impl;
// Code/os.toml's trusted); Impl.lean: "WriteEmpty"; Assumptions.lean:
// IoCovers's "WriteEmpty" (ErrnoZero's default); Code/os.lean: WriteFile.impl
// (translated). Proofs: Proof/os/OffLong.lean (os.File.Write.wp_emptyK, any
// errno; os.File.Write.wp_emptyW, on a writable fd: an error only with
// ¬ FsNoErrIno), GooseLang/Ext/Fs/Specs.lean (wp_osWriteEmpty),
// NoIoErrSpecs.lean (writeEmpty_noErr, wp_osWriteEmptyW).
//
// Allowed: below, the file .touch made (empty) and WriteFile nil; any errno
// from the open, the empty Write or the close. Under NoIoErr on .touch's
// inode: no error from the empty Write (WriteFile opens O_WRONLY, so its fd
// is writable). Excluded: .touch with data; a change of the offset or the
// file by the empty Write.
//
// Why: measured (TestEmptyWrite, models_test.go: (0, nil) on a writable fd,
// EBADF on a read-only one, size and offset unchanged) and documented: POSIX
// write(): "If nbyte is zero and the file is a regular file, the write()
// function may detect and return errors as described below. In the absence of
// errors, or if error detection is not performed, the write() function shall
// return zero and have no other results"; write(2) says the same of Linux.
// Linux (read in the 7.2 source; C is 7.0, the same code), for what NoIoErr
// claims: vfs_write (fs/read_write.c:667-697) returns EBADF without
// FMODE_WRITE, EINVAL without FMODE_CAN_WRITE (ext4 regular files have it),
// EFAULT for a bad buffer (Go passes a valid one), then rw_verify_area (count
// 0: only a negative offset, which f_pos never is on ext4) and
// ext4_file_write_iter (fs/ext4/file.c:706-736): ext4_emergency_state (EIO
// after a forced shutdown, EROFS when emergency read-only,
// fs/ext4/ext4.h:2412-2419), then ext4_buffered_write_iter (:302-323) whose
// ext4_write_checks returns the count 0 from generic_write_checks_count (`if
// (!*count) return 0`) before any limit or space check, so 0. The emergency
// states (a journal abort: a jbd2 I/O error, or ENOMEM at a critical moment
// in log management, ext4_handle_error's force_ro; or an administrator's
// EXT4_IOC_SHUTDOWN) are I/O errors of the filesystem: NoIoErr's environment
// assumption (assumption_no_io_err.go) excludes them on the covered files,
// and the semantics keeps them. etcd's fileutil.IsDirWriteable writes an
// empty file with WriteFile (from TouchDirAll, the WAL's directory check).
func WriteEmptyFile(dir string) {
	os.WriteFile(dir+"/.touch", []byte(""), 0o600)
	os.Remove(dir + "/.touch")
}
