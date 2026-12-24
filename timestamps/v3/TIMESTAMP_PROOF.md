# Cryptographic Timestamp Proof — paper_shear_flows_beyond_energy_limit (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_shear_flows_beyond_energy_limit (v3)`
- **Proof Package Generated:** `2026-12-24 05:12:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3b64827fdbd00cf04dac36dc07e16de10f22dd9e761340981b2b9550bbbd2357`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:12:21 UTC** (signed by DigiCert, serial `0x54FE4C1DD3B2BDBBA4C42500A6411CB8`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981399 at 2026-12-24 05:59:36 UTC** (block hash `00000000000000000000f86b9b48905180063a81e8cdd04df0793c4750b5c969`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `shear_flows_beyond_energy_limit_v3.pdf` | 1,400,071 | `78b103fe6f59b51fc40fd6a35a250d5e697e42c4f2af2e7f23ff782e02865180` |
| `shear_flows_beyond_energy_limit_v3.tex` | 154,948 | `ccaef89e8df17e0c0975c881b779d2a84afa42fcf8a3dffb98b6db75adf5781a` |
| `shear_flows_beyond_energy_limit_v3_source.zip` | 1,314,437 | `df954596e7fa10933e3b8610f6e0c18aa68b64aca3743e917769918cf9aeb95f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3b64827fdbd00cf04dac36dc07e16de10f22dd9e761340981b2b9550bbbd2357`) at **`2026-12-24 05:12:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `shear_flows_beyond_energy_limit_v3.pdf.tsr` certifies `shear_flows_beyond_energy_limit_v3.pdf` (SHA-256 `78b103fe6f59b51fc40fd6a35a250d5e697e42c4f2af2e7f23ff782e02865180`) at **`2026-12-24 05:12:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3b64827fdbd00cf04dac36dc07e16de10f22dd9e761340981b2b9550bbbd2357`) — **Confirmed in Bitcoin block #981399 at `2026-12-24 05:59:36 UTC`** (block `00000000000000000000f86b9b48905180063a81e8cdd04df0793c4750b5c969`).
- **OpenTimestamps (`.ots`):** `shear_flows_beyond_energy_limit_v3.pdf.ots` certifies `shear_flows_beyond_energy_limit_v3.pdf` (SHA-256 `78b103fe6f59b51fc40fd6a35a250d5e697e42c4f2af2e7f23ff782e02865180`) — **Confirmed in Bitcoin block #981399 at `2026-12-24 05:59:36 UTC`** (block `00000000000000000000f86b9b48905180063a81e8cdd04df0793c4750b5c969`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25588197
- **GitHub:** https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25588197`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_shear_flows_beyond_energy_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_shear_flows_beyond_energy_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `shear_flows_beyond_energy_limit_v3.pdf` and `shear_flows_beyond_energy_limit_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
