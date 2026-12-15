#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
exec "$(dirname "$0")/../checker/check-controls"
