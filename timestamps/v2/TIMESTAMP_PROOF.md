# Cryptographic Timestamp Proof — paper_tangent-space-dynamical-manin-mumford (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_tangent-space-dynamical-manin-mumford (v2)`
- **Proof Package Generated:** `2026-12-23 15:04:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e3574e6bd18d4423058c4828fffe1a37e75507a89219aeba9040fe89feb148c7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:04:31 UTC** (signed by DigiCert, serial `0xFB7A327111DC6114C1F7B698F3BA0B38`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981319 at 2026-12-23 15:19:56 UTC** (block hash `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `tangent_space_dynamical_manin_mumford_v2_frozen.pdf` | 513,312 | `52e1b914097218f3a6cdc3aa7a083610e1928f80fb7aa149d3758835ab1fea9f` |
| `tangent_space_dynamical_manin_mumford_v2_source.zip` | 17,148 | `315fd681be127c6d07e18e8743a604c6ae7b07e28d3da133b0e1dad92c035c65` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e3574e6bd18d4423058c4828fffe1a37e75507a89219aeba9040fe89feb148c7`) at **`2026-12-23 15:04:31 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `tangent_space_dynamical_manin_mumford_v2_frozen.pdf.tsr` certifies `tangent_space_dynamical_manin_mumford_v2_frozen.pdf` (SHA-256 `52e1b914097218f3a6cdc3aa7a083610e1928f80fb7aa149d3758835ab1fea9f`) at **`2026-12-23 15:04:31 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e3574e6bd18d4423058c4828fffe1a37e75507a89219aeba9040fe89feb148c7`) — **Confirmed in Bitcoin block #981319 at `2026-12-23 15:19:56 UTC`** (block `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`).
- **OpenTimestamps (`.ots`):** `tangent_space_dynamical_manin_mumford_v2_frozen.pdf.ots` certifies `tangent_space_dynamical_manin_mumford_v2_frozen.pdf` (SHA-256 `52e1b914097218f3a6cdc3aa7a083610e1928f80fb7aa149d3758835ab1fea9f`) — **Confirmed in Bitcoin block #981319 at `2026-12-23 15:19:56 UTC`** (block `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25569189
- **GitHub:** https://github.com/david44hello/paper_tangent-space-dynamical-manin-mumford/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25569189`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_tangent-space-dynamical-manin-mumford/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_tangent-space-dynamical-manin-mumford`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_tangent-space-dynamical-manin-mumford (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `tangent_space_dynamical_manin_mumford_v2_frozen.pdf` and `tangent_space_dynamical_manin_mumford_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
