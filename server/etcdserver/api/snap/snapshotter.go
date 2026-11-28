// Copyright 2015 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package snap

import (
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"go.uber.org/zap"

	"go.etcd.io/raft/v3/raftpb"
)

type Snapshotter struct {
	lg       *zap.Logger
	dir      string
	fsyncDir func(string) error
}

func New(lg *zap.Logger, dir string) *Snapshotter {
	if lg == nil {
		lg = zap.NewNop()
	}

	return &Snapshotter{
		lg:       lg,
		dir:      dir,
		fsyncDir: fsyncSnapDir,
	}
}

// Clean up stale broken snapshot files left behind by crashes during snapshot creation.
// Keep only the most recent broken snapshot to avoid unbounded disk usage.
func cleanupBrokenSnapshots(dir string, keep int, lg *zap.Logger) {
	files, err := filepath.Glob(filepath.Join(dir, "*.snap.broken"))
	if err != nil {
		lg.Warn("failed to list broken snapshots", zap.Error(err))
		return
	}
	if len(files) <= keep {
		return
	}

	sort.Slice(files, func(i, j int) bool {
		fi, err1 := os.Stat(files[i])
		fj, err2 := os.Stat(files[j])
		if err1 != nil || err2 != nil {
			return files[i] > files[j] // fallback deterministic order
		}
		return fi.ModTime().After(fj.ModTime())
	})

	for _, f := range files[keep:] {
		if err := os.Remove(f); err != nil && !os.IsNotExist(err) {
			lg.Warn("failed to remove broken snapshot", zap.String("path", f), zap.Error(err))
		}
	}
}

func (s *Snapshotter) ReleaseSnapDBs(snap *raftpb.Snapshot) error {
	dir, err := os.Open(s.dir)
	if err != nil {
		return err
	}
	defer dir.Close()
	filenames, err := dir.Readdirnames(-1)
	if err != nil {
		return err
	}
	for _, filename := range filenames {
		if strings.HasSuffix(filename, ".snap.db") {
			hexIndex := strings.TrimSuffix(filepath.Base(filename), ".snap.db")
			index, err := strconv.ParseUint(hexIndex, 16, 64)
			if err != nil {
				s.lg.Error("failed to parse index from filename", zap.String("path", filename), zap.String("error", err.Error()))
				continue
			}
			if index < snap.Metadata.GetIndex() {
				s.lg.Info("found orphaned .snap.db file; deleting", zap.String("path", filename))
				if rmErr := os.Remove(filepath.Join(s.dir, filename)); rmErr != nil && !os.IsNotExist(rmErr) {
					s.lg.Error("failed to remove orphaned .snap.db file", zap.String("path", filename), zap.String("error", rmErr.Error()))
				}
			}
		}
	}
	return nil
}
