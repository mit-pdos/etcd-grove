/*
 *
 * Copyright 2020 gRPC authors.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 */

package grpclog

import (
	"fmt"
)

// MODEL: a no-op logging model, a known limitation (#81, coordinator-E for Upamanyu, 7389882852;
// the standing decision of #71: logging models slightly too weak are tolerated, documented): the
// non-fatal methods of a component logger (Info, Warning and Error, each plain, f, ln and Depth)
// return at once, as Perennial's model of the standard library's log.Printf does. grpc-go formats the
// message and passes it to the installed logger (grpclog/internal's LoggerV2Impl or
// DepthLoggerV2Impl: grpc's default, or the one a program installs with SetLoggerV2); the model calls
// no logger, so a program-supplied logger's methods never run from these calls (and grpc's default
// writes nothing to stderr from them). The Fatal methods are grpc-go's (they log, then exit). See
// models/README.md, "The grpc model", known limitations.

// componentData records the settings for a component.
type componentData struct {
	name string
}

var cache = map[string]*componentData{}

func (c *componentData) InfoDepth(depth int, args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) WarningDepth(depth int, args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) ErrorDepth(depth int, args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) FatalDepth(depth int, args ...any) {
	args = append([]any{"[" + string(c.name) + "]"}, args...)
	FatalDepth(depth+1, args...)
}

func (c *componentData) Info(args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Warning(args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Error(args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Fatal(args ...any) {
	c.FatalDepth(1, args...)
}

func (c *componentData) Infof(format string, args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Warningf(format string, args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Errorf(format string, args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Fatalf(format string, args ...any) {
	c.FatalDepth(1, fmt.Sprintf(format, args...))
}

func (c *componentData) Infoln(args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Warningln(args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Errorln(args ...any) {
	// MODEL: a no-op (see the note above componentData).
}

func (c *componentData) Fatalln(args ...any) {
	c.FatalDepth(1, args...)
}

func (c *componentData) V(l int) bool {
	return V(l)
}

// Component creates a new component and returns it for logging. If a component
// with the name already exists, nothing will be created and it will be
// returned. SetLoggerV2 will panic if it is called with a logger created by
// Component.
func Component(componentName string) DepthLoggerV2 {
	if cData, ok := cache[componentName]; ok {
		return cData
	}
	c := &componentData{componentName}
	cache[componentName] = c
	return c
}
